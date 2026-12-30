module

public import GS.Slices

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

def errorTerm (d : Degrees) (h k : ℕ) := k * loss d h + 2 * (k:ℝ)^2 * lg (cap d)

lemma gain (k : ℕ) : ∀ᶠ n in along,
    (k:ℝ) / slope d - errorTerm d h k / (((S.term n).r+1 : ℕ):ℝ) ≤
      ∫ l, meter S k l ∂(trials S n : Measure _) := by
  filter_upwards [total S k] with n a
  let N := (S.term n).r+1
  have pos : (0:ℝ) < N := by unfold N;positivity
  rw [trials,empirical_integral,avg_swap]
  apply avg_lower
  intro p
  have q (i : Fin N) : meter S k (draw S n (i,p)) = reading S n k p i.val := by
    rw [reading,dite_eq_left (Nat.le_of_lt_succ i.isLt)]
    rfl
  simp_rw [q]
  rw [avg_range]
  apply (le_div_iff₀ pos).mpr
  rw [sub_mul,div_mul_cancel₀ _ pos.ne']
  apply le_trans _ (a p)
  unfold errorTerm N
  exact le_of_eq (by ring)

include m in
theorem positive (k : ℕ) : (k:ℝ) / slope d ≤ ∫ l, meter S k l ∂(μ : Measure _) := by
  let _ := compact S
  have t := (tendsto_const_nhds (x:=(k:ℝ)/slope d)).sub
    ((lengths S).const_div_atTop (errorTerm d h k))
  rw [sub_zero] at t
  exact le_of_tendsto_of_tendsto t
    (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace (meter_cont S k) m)
    (gain S k)
end PathLaw
end
end GS
