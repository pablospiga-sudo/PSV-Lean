module

public import PSV.ClassWindows

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

variable (T : Term.{v} d h c)
def tier (x : Node d) : ℕ → Subgroup T.G
  | 0 => ⊥
  | i+1 => Layer (tree d) T.A c.2.2.val T.r x (min i T.r)

lemma tier_eq (x : Node d) (hi : i ≤ T.r) :
    tier T x (i+1) = Layer (tree d) T.A c.2.2.val T.r x i := by
  simp [tier,hi]

instance tier_fin (x : Node d) (i : ℕ) : Finite (tier T x i) := by
  cases i with
  | zero => simp [tier]; infer_instance
  | succ i => exact T.D.layer_finite x (min_le_right i T.r) _

lemma tiers (x : Node d) : Monotone (tier T x) := by
  intro i j h
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact layer_mono (min_le_min_right _ (by omega : i ≤ j))

def weight (i : ℕ) := lg (Nat.card (tier T o i))
def fee (w i : ℕ) := weight T (i+w) - weight T i

lemma fee_index (x : Node d) (w i : ℕ) :
    fee T w i = lg ((tier T x i).relIndex (tier T x (i+w))) := by
  have e (k : ℕ) : weight T k = lg (Nat.card (tier T x k)) := by
    cases k with
    | zero => rfl
    | succ k => exact congrArg lg (T.D.layer_card _ _ _ _ _)
  have f := relIndex_mul_card (tier T x i) (tier T x (i+w))
  rw [inf_eq_left.mpr (tiers T x (by omega : i ≤ i+w))] at f
  rw [fee,e,e,← f,lg_mul (Nat.pos_of_ne_zero ri_ne) Nat.card_pos,add_sub_cancel_right]

lemma fee_pos (w i : ℕ) : 0 ≤ fee T w i := by rw [fee_index T o];exact lg_nonneg _

lemma lg_two_pow (m : ℕ) : lg (2^m) = m := by
  rw [lg_pow,lg,Nat.cast_ofNat,div_self logtwo.ne',mul_one]

lemma from_lg {a m : ℕ} (e : lg a ≤ m) : a ≤ 2^m := by
  by_contra! h
  have t := Real.log_lt_log (show (0:ℝ) < ((2^m:ℕ):ℝ) by positivity)
    (show ((2^m:ℕ):ℝ) < (a:ℝ) by exact_mod_cast h)
  exact (not_lt_of_ge (e.trans_eq (lg_two_pow m).symm)) (div_lt_div_of_pos_right t logtwo)

lemma weight_le (hr : 1 ≤ T.r) (i : ℕ) :
    weight T i ≤ constant d h * (((T.r+1:ℕ)):ℝ) := by
  have f : Nat.card (tier T o i) ≤ 2^(constant d h * (T.r+1)) := by
    apply le_trans _ ((T.D.lemma_2_2 T.L hr index_ne_zero T.idx o).1 0 (Nat.zero_le _))
    let _ := T.D.finite_ball o 0
    apply card_le_of_le
    cases i with
    | zero => exact bot_le
    | succ i => exact (T.D.layer_ball (min_le_right i T.r)).trans (ball_sub (Nat.zero_le _))
  simpa only [weight,lg_two_pow,Nat.cast_mul] using lg_mono Nat.card_pos f

def mid (r k : ℕ) := (Finset.range (r+1)).filter (fun i => k ≤ i ∧ i+k ≤ r)
@[simp] lemma in_mid {r : ℕ} : i ∈ mid r k ↔ k ≤ i ∧ i+k ≤ r := by
  simp [mid];omega

lemma fee_total (hr : 1 ≤ T.r) (w k : ℕ) (f : ℕ → ℕ)
    (hi : Set.InjOn f ↑(mid T.r k)) (hb : ∀ i ∈ mid T.r k, f i ≤ T.r) :
    ∑ i ∈ mid T.r k, fee T w (f i) ≤ (w:ℝ)*constant d h*((T.r+1:ℕ):ℝ) := by
  rw [← Finset.sum_image hi]
  have sub : (mid T.r k).image f ⊆ Finset.range (T.r+1) := by
    intro i m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb j h))
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => fee_pos T w i)).trans
  unfold fee
  rw [shift_total,mul_assoc]
  apply (sub_le_self _ (Finset.sum_nonneg fun i _ => lg_nonneg _)).trans
  simpa using Finset.sum_le_sum (s:=Finset.range w) (fun i _ => weight_le T hr (T.r+1+i))

end PathLaw
end
end PSV
