module

public import GS.Widths

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

variable (l : Line d) (a : ℕ) (p q : ℤ)
def band := ⨅ b ∈ Set.Icc p q, width S a (site l b)
def past := ⨅ b ≤ q, width S a (site l b)

lemma mem_band (g : S.HH) :
    g ∈ band S l a p q ↔ ∀ b : ℤ, p ≤ b → b ≤ q → g ∈ width S a (site l b) := by
  simp only [band,Subgroup.mem_iInf,Set.mem_Icc,and_imp]

lemma mem_past (g : S.HH) :
    g ∈ past S l a q ↔ ∀ b : ℤ, b ≤ q → g ∈ width S a (site l b) := by
  simp only [past,Subgroup.mem_iInf]

lemma band_open : IsOpen (band S l a p q : Set S.HH) := by
  simp only [band,Subgroup.coe_iInf]
  exact (Set.finite_Icc p q).isOpen_biInter fun i _ => (width_co S a _).2

lemma band_in (b : ℤ) (e : p ≤ b) (f : b ≤ q) :
    band S l a p q ≤ width S a (site l b) :=
  fun g m => (mem_band S l a p q g).mp m b e f

lemma past_in (b : ℤ) (f : b ≤ q) :
    past S l a q ≤ width S a (site l b) :=
  fun g m => (mem_past S l a q g).mp m b f

lemma band_antitone : Antitone (fun n : ℕ => band S l a (-(n:ℤ)) q) := by
  intro i j h g v
  exact (mem_band S l a _ _ g).mpr fun x b c => (mem_band S l a _ _ g).mp v x (by omega) c

lemma past_eq : past S l a q = ⨅ n : ℕ, band S l a (-(n:ℤ)) q := by
  ext g
  simp only [Subgroup.mem_iInf,mem_band,mem_past]
  exact ⟨fun h _ b _ c => h b c,fun h b c => h (-b).toNat b (by omega) c⟩

lemma past_compact : IsCompact (past S l a q : Set S.HH) := by
  apply (width_co S a (site l q)).1.of_isClosed_subset _ (past_in S l a q q le_rfl)
  rw [past_eq,Subgroup.coe_iInf]
  exact isClosed_iInter fun _ => Subgroup.isClosed_of_isOpen _ (band_open S l a _ q)

lemma band_next (h : p ≤ q) :
    band S l a p (q+1) = width S a (site l (q+1)) ⊓ band S l a p q := by
  ext g
  rw [Subgroup.mem_inf,mem_band,mem_band]
  refine ⟨fun u => ⟨u _ (by omega) le_rfl,fun x b e => u x b (by omega)⟩,?_⟩
  rintro ⟨v,u⟩ x b e
  rcases eq_or_lt_of_le e with rfl|e
  · exact v
  exact u _ b (by omega)

lemma past_band (h : p ≤ q) :
    band S l a p q ⊓ past S l a p = past S l a q := by
  ext g
  rw [Subgroup.mem_inf,mem_band,mem_past,mem_past]
  exact ⟨fun e i b => (le_total i p).elim (e.2 i) (fun u => e.1 i u b),
    fun e => ⟨fun i _ v => e i v,fun i v => e i (v.trans h)⟩⟩

lemma band_anti {a b : ℕ} (e : a ≤ b) : band S l b p q ≤ band S l a p q :=
  fun g u => (mem_band S l _ p q g).mpr fun i v w =>
    width_anti S _ e ((mem_band S l b p q g).mp u i v w)

lemma past_anti {r : ℤ} (e : p ≤ r) : past S l a r ≤ past S l a p :=
  fun g u => (mem_past S l _ _ g).mpr fun i v => (mem_past S l _ _ g).mp u i (v.trans e)

lemma width_move {m : Line d} {g : S.HH} {j : ℤ} (u : Carries S g j l m) (b : S.HH) :
    b ∈ width S a (site m p) ↔ g⁻¹*b*g ∈ width S a (site l (p+j)) := by
  rw [u p,← width_cj,cj_iff]

lemma band_move {m : Line d} {g : S.HH} {j : ℤ} (u : Carries S g j l m) :
    band S m a p q = cj g (band S l a (p+j) (q+j)) := by
  ext b
  rw [cj_iff,mem_band,mem_band]
  simp only [width_move S l a _ u]
  refine ⟨fun e i c f => ?_,fun e i c f => e (i+j) (by omega) (by omega)⟩
  simpa using e (i-j) (by omega) (by omega)

lemma past_move {m : Line d} {g : S.HH} {j : ℤ} (u : Carries S g j l m) :
    past S m a q = cj g (past S l a (q+j)) := by
  ext b
  rw [cj_iff,mem_past,mem_past]
  simp only [width_move S l a _ u]
  refine ⟨fun e i c => ?_,fun e i c => e (i+j) (by omega)⟩
  simpa using e (i-j) (by omega)

end PathLaw
end
end GS
