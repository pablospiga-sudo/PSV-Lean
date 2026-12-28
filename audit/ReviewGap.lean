import PSV

/-! A downstream derivation of the quantitative estimate in Section 11.2.
The main proof uses stabilisation of the increasing integer indices. -/

open PSV PSV.PathLaw MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ReviewGap
universe v
variable {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c)
variable {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

def gap (d : ℕ) := lg d - lg (d-1)

lemma gap_le {x y : ℕ} (a : x ≠ 0) (b : x < y) (e : y ≤ d) :
    gap d ≤ lg y - lg x := by
  have t : d*x ≤ y*(d-1) := by
    have r := Nat.mul_le_mul_left d (show x+1 ≤ y from b)
    rw [Nat.mul_add,Nat.mul_one,mul_comm d y] at r
    rw [Nat.mul_sub,Nat.mul_one];omega
  have m := lg_mono (Nat.mul_pos (by omega : 0 < d) (Nat.pos_of_ne_zero a)) t
  rw [lg_mul (by omega) (by omega),lg_mul (by omega) (by omega)] at m
  unfold gap;linarith

def lossEvent (a n : ℕ) := {l : Line d | remaining S a (n-1) l < branches S l}

lemma loss_meas (a n : ℕ) : MeasurableSet (lossEvent S a n) := by
  have e : lossEvent S a n =
      {l | increment S 0 a (n-1) l < ordinary S 0 l} := by
    ext l
    change remaining S a (n-1) l < branches S l ↔ lg (remaining S a (n-1) l) < lg (branches S l)
    have p := remain_pos S a (n-1) l
    have q := branches_pos S l
    refine ⟨fun h => lt_of_le_of_ne (lg_mono (Nat.pos_of_ne_zero p) h.le)
      (fun t => h.ne (lg_inj p q t)),fun h => ?_⟩
    exact lt_of_not_ge (fun t => h.not_ge (lg_mono (Nat.pos_of_ne_zero q) t))
  rw [e,← flat]
  exact measurableSet_lt (increment_meas S _ _ _) (increment_meas S _ _ _)

include L in
theorem quantitative_loss (a n : ℕ) :
    n * gap d * (μ : Measure _).real (lossEvent S a n) ≤
      n * beta S μ 0 - (∫ l, restricted S 0 a n l ∂(μ : Measure _)) := by
  let D := lossEvent S a n
  let f (l : Line d) := gap d * D.indicator (1 : Line d → ℝ) l
  have u : Integrable f (μ : Measure _) :=
    ((integrable_const (1:ℝ)).indicator (loss_meas S a n)).const_mul _
  have v (j : ℕ) (h : j ∈ Finset.range n) :
      gap d * (μ : Measure _).real D ≤ beta S μ 0 - (∫ l, increment S 0 a j l ∂(μ : Measure _)) := by
    have t : (∫ l, f l ∂(μ : Measure _)) = gap d * (μ : Measure _).real D := by
      unfold f;rw [integral_const_mul,integral_indicator_one (loss_meas S a n)]
    rw [← t,beta,← integral_sub (ordinary_int S 0 μ) (increment_int S _ _ _ μ)]
    refine integral_mono u ((ordinary_int S 0 μ).sub (increment_int S _ _ _ μ)) fun l => ?_
    change gap d * D.indicator (1 : Line d → ℝ) l ≤ lg (branches S l) - lg (remaining S a j l)
    by_cases b : l ∈ D
    · rw [Set.indicator_of_mem b,Pi.one_apply,mul_one]
      rw [Finset.mem_range] at h
      exact gap_le (remain_pos S _ _ _) ((remain_mono S a l (show j ≤ n-1 by omega)).trans_lt b)
        (branches_bound S l)
    rw [Set.indicator_of_notMem b,mul_zero]
    exact sub_nonneg.mpr (lg_mono (Nat.pos_of_ne_zero (remain_pos S _ _ _)) (remain_le S _ _ _))
  have p := Finset.sum_le_sum v
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    nsmul_eq_mul,← mul_assoc] at p
  rw [(mixed_mean S L 0 a n (Nat.zero_le _)).2]
  exact p
end ReviewGap

#print axioms ReviewGap.quantitative_loss
