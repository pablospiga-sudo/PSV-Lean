module

public import GS.Tariff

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

lemma row_le (f : Line d → ℝ) (hf : ∀ l, f l ≤ 1) (n i : ℕ) : row S n f i ≤ 1 := by
  unfold row;split
  · exact (avg_mono (g:=fun _ => 1) (fun _ => hf _)).trans_eq (avg_const 1)
  exact zero_le_one

lemma edge_total {N k : ℕ} (a : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (b : ∀ i, a i ≤ B) (p : 2*k ≤ N+1) :
    ∑ i ∈ Finset.range (N+1), a i ≤ ∑ i ∈ mid N k, a i + 2*k*B := by
  let f (i : ℕ) := if k ≤ i ∧ i+k ≤ N then (0:ℝ) else B
  have v := edges f p (le_refl (0:ℝ)) (B:=B) (by intro i;unfold f;split <;> simp [abs_of_nonneg hb,hb])
    (by intro i l u;simp [f,l,Nat.le_of_lt_succ u])
  rw [mul_zero,zero_add] at v
  rw [mid,Finset.sum_filter]
  refine le_trans ?_ (add_le_add_right ((le_abs_self _).trans v) _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold f;split <;> simp [b i]

include L in
theorem row_limit (f : Line d → ℝ) (cf : Continuous f) (hf : ∀ l, f l ≤ 1)
    {M C : ℝ} (m : 0 ≤ M) (k : ℕ)
    (u : ∀ᶠ n in along, ∑ i ∈ mid (S.term n).r k, M * row S n f i ≤ C * (((S.term n).r+1:ℕ):ℝ)) :
    M * (∫ l, f l ∂(μ : Measure _)) ≤ C := by
  let _ := compact S
  have w := (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace cf L.limit).const_mul M
  have v := ((lengths S).const_div_atTop (2*k*M)).const_add C
  rw [add_zero] at v
  refine le_of_tendsto_of_tendsto w v ?_
  filter_upwards [u,late (2*k)] with n a b
  have := (S.big n).1
  have q := edge_total (fun i => M * row S n f i) m
    (fun i => mul_le_of_le_one_right m (row_le S f hf n i)) (by omega : 2*k ≤ (S.term n).r+1)
  rw [row_sum,← mul_div_assoc,Finset.mul_sum,← sub_le_iff_le_add,← sub_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end PathLaw
end
end GS
