module

public import GS.PastCost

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

variable (a b n : ℕ) (l : Line d)

def runCost (R : Subgroup S.HH) := toll (band S l a 0 n) R
def initial := toll (width S a (site l 0)) (S.upstairsK (site l 0))
def unrestricted := runCost S a n l (S.upstairsK (site l 0))
def restricted := runCost S a n l (past S l b 0)

lemma band_single : band S l a 0 0 = width S a (site l 0) := by
  ext g
  rw [mem_band]
  exact ⟨fun u => u 0 le_rfl le_rfl,fun u i b c => by
    rw [show i = 0 by omega];exact u⟩

lemma past_root : past S l a 0 ≤ S.upstairsK (site l 0) := by
  have t := (past_in S l a 0 0 le_rfl).trans (width_le S _ _)
  exact t

lemma future (r : a ≤ b) :
    band S l a 0 n ⊓ past S l b 0 = past S l b 0 ⊓ past S l a n := by
  ext g
  simp only [Subgroup.mem_inf,mem_past,mem_band]
  constructor
  · rintro ⟨v,u⟩
    exact ⟨u,fun i w => (le_total i 0).elim (fun h => width_anti S _ r (u i h)) (fun h => v i h w)⟩
  exact fun e => ⟨fun i _ w => e.2 i w,e.1⟩

lemma restricted_self : restricted S a a n l = toll (past S l a n) (past S l a 0) := by
  unfold restricted runCost toll
  rw [← inf_relIndex_right,past_band S l a 0 n (by omega)]

lemma run_next {R : Subgroup S.HH} (h : R ≤ S.upstairsK (site l 0)) :
    runCost S a (n+1) l R = runCost S a n l R +
      toll (width S a (site l ((n:ℤ)+1))) (band S l a 0 n ⊓ R) := by
  unfold runCost
  rw [Nat.cast_succ,band_next S l _ _ _ (by omega)]
  exact toll_chain (toll_ne (compact_index (S.upstairs_open (site l 0)).1 (width_co S _ _).2) h)
    (toll_ne (compact_index (S.upstairs_open (site l 0)).1 (band_open S _ _ _ _)) h)

lemma toll_turn (g : S.HH) (U R : Subgroup S.HH) :
    toll (cj g U) (cj g R) = toll U R :=
  congrArg lg (relIndex_map_map_of_injective U R (f:=(MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective)

lemma free_step {m : Line d} {g : S.HH} (u : Carries S g n l m) :
    unrestricted S a (n+1) l = unrestricted S a n l + immediate S a n m := by
  have h := (band_in S l a 0 n 0 le_rfl (by omega)).trans (width_le S _ _)
  unfold unrestricted immediate nextToll
  rw [run_next S a n l le_rfl,inf_eq_left.mpr h,band_move S l _ _ _ u,
    neg_add_cancel,zero_add,u 1,← width_cj,toll_turn,add_comm (1:ℤ)]

lemma mixed_step (r : a ≤ b) {m : Line d} {g : S.HH} (u : Carries S g n l m) :
    restricted S a b (n+1) l = restricted S a b n l + increment S a b n m := by
  unfold restricted increment nextToll memory
  rw [run_next S a n l (past_root S b l),future S a b n l r,past_move S l b _ u,
    past_move S l a _ u,neg_add_cancel,zero_add,← cj_inf,u 1,← width_cj,toll_turn,add_comm (1:ℤ)]

include L in
lemma expected_chain (F f : ℕ → Line d → ℝ) (x : Line d → ℝ)
    (start : ∀ l, F 0 l = x l) (base : Integrable x (μ : Measure _)) (m : ∀ i, Measurable (f i)) (p : ∀ i, Integrable (f i) (μ : Measure _))
    (step : ∀ i : ℕ, ∀ l y g, Carries S g i l y → F (i+1) l = F i l + f i y) :
    Integrable (F n) (μ : Measure _) ∧ (∫ l, F n l ∂(μ : Measure _)) =
      (∫ l, x l ∂(μ : Measure _)) + ∑ i ∈ Finset.range n, ∫ l, f i l ∂(μ : Measure _) := by
  induction n with
  | zero =>
    rw [show F 0 = x from funext start]
    exact ⟨base,by simp⟩
  | succ n ih =>
    obtain ⟨τ,q,t⟩ := shift S L n
    have e : F (n+1) = fun l => F n l + f n (τ l) :=
      funext fun l => step _ l _ _ (t l).choose_spec
    have v := q.integrable_comp_of_integrable (p n)
    rw [e]
    refine ⟨ih.1.add v,?_⟩
    change Integrable (fun l => f n (τ l)) (μ : Measure _) at v
    dsimp only
    rw [integral_add ih.1 v,ih.2,Finset.sum_range_succ,add_assoc,
      ← integral_map_of_stronglyMeasurable q.measurable (m n).stronglyMeasurable,q.map_eq]

end PathLaw
end
end GS
