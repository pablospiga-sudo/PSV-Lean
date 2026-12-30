module

public import GS.TransportLine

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

def First (l : Line d) (t : ℕ) (ε i : ℤ) (z : S.D) :=
  hit S t (site l (ε*i)) z ∧ ∀ j : ℤ, j < i → ¬hit S t (site l (ε*j)) z

def Arrival (t : ℕ) (ε i : ℤ) (k : ℕ) : Set (Line d) :=
  {l | ∃ z, First S l t ε i z ∧ hit S t (site l (ε*(i+k))) z}

lemma arrival_meas (t : ℕ) (ε i : ℤ) (k : ℕ) : MeasurableSet (Arrival S t ε i k) := by
  apply mex
  intro z
  rw [Set.ofPred_and];apply MeasurableSet.inter
  case h₂ => exact hit_meas S _ _ _
  unfold First;rw [Set.ofPred_and];apply MeasurableSet.inter
  · exact hit_meas S _ _ _
  apply mall
  intro j
  exact mif (q:=fun l : Line d => ¬hit S t (site l (ε*j)) z) (hit_meas S _ _ _).compl

lemma first_move {l m : Line d} (ε i b : ℤ) (a : S.HH) (p : Carries S a (ε*b) l m)
    (t : ℕ) (z : S.D) :
    First S m t ε i (S.rot a z) ↔ First S l t ε (i+b) z := by
  unfold First
  simp only [moved_hit S p,← mul_add]
  refine and_congr_right fun _ => ⟨fun u j h => ?_,fun u j h => u _ (by omega : j+b < i+b)⟩
  simpa using u (j-b) (by omega)

include L in
lemma arrival_eq (t : ℕ) (ε i : ℤ) (k : ℕ) :
    (μ : Measure _) (Arrival S t ε i k) = (μ : Measure _) (Arrival S t ε (-(k:ℤ)) k) := by
  obtain ⟨τ,h,v⟩ := shift S L (ε*(i+k))
  rw [← h.measure_preimage (arrival_meas S t ε (-(k:ℤ)) k).nullMeasurableSet]
  congr 1;ext l
  obtain ⟨a,p⟩ := v l
  change (∃ z, _ ∧ _) ↔ ∃ z, First S (τ l) t ε (-(k:ℤ)) z ∧ _
  conv_rhs => rw [(S.rot a).surjective.exists]
  simp only [first_move S ε _ (i+k) a p,moved_hit S p,← mul_add,
    show -(k:ℤ)+(i+k) = i by omega,neg_add_cancel,zero_add]

def twoSizes (t : ℕ) := Nat.card (S.F (anchorAt d false) t) + Nat.card (S.F (anchorAt d true) t)
lemma arrivals_bound (t : ℕ) (ε : ℤ) (l : Line d) (n : ℕ) :
    ∑ k ∈ Finset.range n, (Arrival S t ε (-(k:ℤ)) k).indicator (1 : Line d → ℝ≥0∞) l ≤
      (twoSizes S t : ℝ≥0∞) := by
  classical
  simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]
  let J := (Finset.range n).filter (fun k : ℕ => l ∈ Arrival S t ε (-(k:ℤ)) k)
  have f (k : J) : ∃ z, First S l t ε (-(k.val:ℤ)) z ∧ hit S t (site l 0) z := by
    obtain ⟨z,u,h⟩ := (Finset.mem_filter.mp k.property).2
    exact ⟨z,u,by simpa only [neg_add_cancel,mul_zero] using h⟩
  let g (k : J) : S.F (site l 0) t := ⟨(f k).choose.val,(f k).choose_spec.2⟩
  have inj : Function.Injective g := by
    intro k j e
    have d : (f k).choose = (f j).choose := Subtype.ext (congrArg (fun x : S.F (site l 0) t => x.val) e)
    have a := (f k).choose_spec.1
    rw [d] at a
    have b := (f j).choose_spec.1
    apply Subtype.ext
    have h : ¬ -(j.val:ℤ) < -(k.val:ℤ) := fun h => a.2 _ h b.1
    have w : ¬ -(k.val:ℤ) < -(j.val:ℤ) := fun h => b.2 _ h a.1
    omega
  have u := Nat.card_le_card_of_injective g inj
  have b : Nat.card (S.F (site l 0) t) ≤ twoSizes S t := by
    rw [site_zero,twoSizes]
    cases kind l <;> omega
  have v := u.trans b
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at v
  exact Nat.cast_le.mpr (by simpa [J] using v)

include L in
lemma finite_gaps (t : ℕ) (ε i : ℤ) :
    ∀ᵐ l ∂(μ : Measure _), ∀ᶠ k in atTop, l ∉ Arrival S t ε i k := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (twoSizes S t)) ?_
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  let E (k : ℕ) := Arrival S t ε (-(k:ℤ)) k
  have eq (k : ℕ) : (μ : Measure _) (Arrival S t ε i k) =
      ∫⁻ l, (E k).indicator 1 l ∂(μ : Measure _) :=
    (arrival_eq S L t ε i k).trans (lintegral_indicator_one (arrival_meas S t ε _ k)).symm
  simp_rw [eq]
  rw [← lintegral_finsetSum _ (fun k _ => measurable_one.indicator (arrival_meas S t ε _ k))]
  exact (lintegral_mono (fun l => arrivals_bound S t ε l n)).trans (by simp)

end PathLaw
end
end GS
