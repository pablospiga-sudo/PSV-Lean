module

public import GS.PairedSites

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

lemma avoid_eventually {l t : ℕ} (y : Line d) (p : ¬Many l (fun z => z ∈ tail S y 1)) :
    ∀ᶠ k : ℕ in atTop, y ∈ failSet S l t k := by
  let f (z : S.F (site y 0) t) : S.D := ⟨z.val,S.F_D (site y 0) t z.property⟩
  have v : ∀ᶠ k : ℕ in atTop, ∀ z : S.F (site y 0) t,
      hit S t (site y k) (f z) → f z ∈ tail S y 1 := by
    refine eventually_all.mpr fun z => ?_
    by_cases b : f z ∈ tail S y 1
    · exact Eventually.of_forall fun _ _ => b
    have a : ¬ ∃ᶠ k : ℕ in atTop, hit S t (site y k) (f z) := by
      intro q
      apply b
      apply frequent_tail S (t:=t)
      simpa only [one_mul] using frequently_atTop.mp q
    exact (not_frequently.mp a).mono fun _ e m => (e m).elim
  filter_upwards [v] with k a
  rintro ⟨g,i,h⟩
  exact p ⟨g,i,fun b => a ⟨(g b).val,(h b).1⟩ (h b).2⟩

lemma eliminate_cost {x C : ℝ} (p : ∀ m : ℕ, (m:ℝ)*x ≤ C) : x ≤ 0 := by
  by_contra! h
  obtain ⟨m,e⟩ := exists_nat_gt (C/x)
  exact ((div_lt_iff₀ h).mp e).not_ge (p m)

include L in
lemma many_tail (l : ℕ) :
    ∀ᵐ y ∂(μ : Measure _), Many l (fun z => z ∈ tail S y 1) := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  let j := l^(rate (cap d))
  apply eliminate_cost (C:=8*((j+3:ℕ):ℝ)*constant (cap d) h)
  intro M
  let E (k : ℕ) := failSet S l (depth d h M) k
  let A (i : ℕ) := {y | ∀ k ≥ i, y ∈ E k}
  have h : Monotone A := fun _ _ e _ m k u => m k (e.trans u)
  have f : {y | ¬ Many l (fun z => z ∈ tail S y 1)} ⊆ ⋃ i, A i :=
    fun y p => Set.mem_iUnion.mpr (eventually_atTop.mp (avoid_eventually S y p))
  apply (mul_le_mul_of_nonneg_left (measureReal_mono f) (Nat.cast_nonneg M)).trans
  have a := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure _) (⋃ i, A i))).comp
    (tendsto_measure_iUnion_atTop h)
  apply le_of_tendsto (a.const_mul (M:ℝ))
  exact Eventually.of_forall fun i => (mul_le_mul_of_nonneg_left
    (measureReal_mono (show A i ⊆ E i from fun _ p => p i le_rfl)) (Nat.cast_nonneg M)).trans
      (paired_bound S L (l:=l) (j:=j) le_rfl M i)

include L in
theorem section_nine :
    ∀ᵐ y ∂(μ : Measure _), tail S y (-1) = tail S y 1 ∧ (tail S y 1).Infinite := by
  filter_upwards [recurrence S L,ae_all_iff.mpr (many_tail S L)] with y e a
  refine ⟨e,fun f => ?_⟩
  let _ := f.to_subtype
  obtain ⟨g,i,h⟩ := a (Nat.card (tail S y 1)+1)
  have u := Nat.card_le_card_of_injective (fun b => (⟨g b,h b⟩ : tail S y 1))
    (fun _ _ m => i (congrArg Subtype.val m))
  rw [Nat.card_fin] at u;exact (Nat.not_succ_le_self _) u

end PathLaw
end
end GS
