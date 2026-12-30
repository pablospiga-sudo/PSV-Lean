module

public import GS.Boundary

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample
variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))

include m in
theorem preserve {τ : Line d → Line d} {s : ℕ} (ht : Continuous τ) (h : Matching S τ s) :
    MeasurePreserving τ (μ : Measure (Line d)) μ := by
  let _ := compact S
  refine ⟨ht.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map_of_stronglyMeasurable ht.measurable f.continuous.stronglyMeasurable,
    ← sub_eq_zero,← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε ep
  rw [zero_add]
  obtain ⟨k,e⟩ := matched S h f f.continuous ep
  let B := 2*k*(2*‖f‖) + s*(2*‖f‖)
  have bd (l) : |f l| ≤ ‖f‖ := f.norm_coe_le_norm l
  have cv := (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
    (f.continuous.comp ht) m).sub
      (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace f.continuous m)
  have u := (tendsto_const_nhds (x:=ε)).add ((lengths S).const_div_atTop B)
  rw [add_zero] at u
  apply le_of_tendsto_of_tendsto cv.abs u
  filter_upwards [e,late (2*k)] with n en hn
  have r := (S.big n).1
  let N := (S.term n).r+1
  have np : (0:ℝ) < N := by unfold N; positivity
  have b := discrepancy (row S n (f ∘ τ)) (row S n f) (s:=s) (k:=k) (N:=N)
    (by unfold N;omega) ep.le (row_bound S _ (norm_nonneg f) (fun l => bd (τ l)) n)
    (row_bound S _ (norm_nonneg f) bd n) en
  dsimp only [Pi.sub_apply,Function.comp_apply]
  rw [row_sum,row_sum,← sub_div,abs_div,abs_of_pos np]
  apply (div_le_iff₀ np).mpr
  rw [add_mul,div_mul_cancel₀ _ np.ne',mul_comm ε]
  unfold B; rw [← add_assoc]
  exact b

end PathLaw
end
end GS
