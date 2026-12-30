module

public import GS.JointHaar

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample
variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))
open scoped ENNReal
open Measure

def Stationary (μ : ProbabilityMeasure (Line d)) (U : Line d → Line d) :=
  ∀ (f : Line d → ℝ≥0∞), Measurable f →
      (∫⁻ l, ∫⁻ k, f (spin S (proj S k) (U l)) ∂haar S ∂(μ : Measure _)) =
        ∫⁻ l, f l ∂(μ : Measure _)

include m
lemma mixed {U : Line d → Line d} (c : Continuous U)
    (b : MeasurePreserving U (μ : Measure _) μ) : Stationary S μ U := by
  intro f hf
  have co : Continuous (fun z : Line d × Joint S =>
      spin S (proj S z.2) (U z.1)) :=
    (turn S).comp ((c.comp continuous_fst).prodMk continuous_snd)
  rw [lintegral_lintegral_swap (μ:=(μ : Measure _)) (ν:=haar S)
    (f:=fun l k => f (spin S (proj S k) (U l))) (hf.comp co.measurable).aemeasurable]
  have h (k : Joint S) :
      (∫⁻ l, f (spin S (proj S k) (U l)) ∂(μ : Measure _)) =
        ∫⁻ l, f l ∂(μ : Measure _) :=
    ((spin_invariant S m (proj S k)).comp b).lintegral_comp hf
  simp_rw [h]
  rw [lintegral_const,measure_univ,mul_one]

theorem stationary {R : Bool → Node d → Node d → S.H} (r : Flip R) :
    Stationary S μ (forward S r) ∧ Stationary S μ (backward S r) :=
  ⟨mixed S m (forward_cont S r) (shift_invariant S m r),
   mixed S m (backward_cont S r) (reverse_invariant S m r)⟩
end PathLaw
end
end GS
