module

public import GS.RayTransfer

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

def before (μ : ProbabilityMeasure (Line d)) : Measure (Rays d) :=
  (μ : Measure (Line d)).map track
def after (μ : ProbabilityMeasure (Line d)) : Measure (Rays d) :=
  ((μ : Measure (Line d)).prod (haar S)).map (apart S)

instance before_fin (μ : ProbabilityMeasure (Line d)) : IsFiniteMeasure (before μ) := by
  unfold before;infer_instance
instance after_fin (μ : ProbabilityMeasure (Line d)) : IsFiniteMeasure (after S μ) := by
  unfold after;infer_instance

lemma rotation_integral {D : Set (Rays d)} (u : Window k D) :
    (∫ l, rotated S D l ∂(μ : Measure _)) = (after S μ).real D := by
  let _ := compact S
  rw [← integral_indicator_one (window_clopen u).2.measurableSet,after,
    integral_map (apart_cont S).measurable.aemeasurable
      ((window_clopen u).continuous_indicator continuous_one).aestronglyMeasurable]
  exact (integral_prod _ (compact_int (spinTest_cont S u))).symm

lemma row_lin {X : Type w} [Finite X] (f g : X → ℝ) (b : ℝ) :
    avg (fun x => f x - b*g x) = avg f - b*avg g := by
  let _ := Fintype.ofFinite X
  rw [avg_eq,avg_eq,avg_eq,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc]

lemma code_card {T : Term.{v} d h c} {M : ℝ} (e : fee T 1 (T.r-i) ≤ M) :
    (Nat.card (Codes T i) : ℝ) ≤ (2:ℝ)^M := by
  have e := (fee_index T (here d c i) 1 (T.r-i)).trans e
  rw [relIndex,index_eq_card] at e
  apply (Real.le_rpow_iff_log_le (by exact_mod_cast (Nat.card_pos : 0 < Nat.card (Codes T i)))
    (by norm_num)).mpr
  exact (div_le_iff₀ logtwo).mp e

lemma cheap_rows {D : Set (Rays d)} (u : Window k D) {M : ℝ} (hm : 0 < M) :
    ∀ᶠ n in along, ∀ i ∈ mid (S.term n).r (k+1),
      M * row S n (fun l => baseTest D l - (2:ℝ)^M * rotated S D l) i ≤
        fee (S.term n) 1 ((S.term n).r-i) := by
  filter_upwards [limited_rotation S u] with n a
  intro i hi
  have b := a i hi
  have w : 0 ≤ row S n (rotated S D) i := by
    unfold row;split
    · apply avg_lower
      intro p
      apply integral_nonneg
      intro g;exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    exact le_rfl
  have eq (f g : Line d → ℝ) (c : ℝ) : row S n (fun l => f l - c*g l) i =
      row S n f i - c*row S n g i := by
    unfold row;split
    · exact row_lin _ _ _
    simp
  rw [eq]
  rcases le_total (fee (S.term n) 1 ((S.term n).r-i)) M with e|e
  · have j := b.trans (mul_le_mul_of_nonneg_right (code_card e) w)
    exact (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr j)).trans (fee_pos _ _ _)
  exact (mul_le_of_le_one_right hm.le ((sub_le_self _ (mul_nonneg (by positivity) w)).trans
    (row_le S _ (fun l => ind_le D (track l)) n i))).trans e

include L in
lemma cylinder_bound {D : Set (Rays d)} (u : Window k D) {M : ℝ} (hm : 0 < M) :
    M * ((before μ).real D - (2:ℝ)^M * (after S μ).real D) ≤ (2 * constant (cap d) h) := by
  let _ := compact S
  have a : Continuous (baseTest D) :=
    ((window_clopen u).continuous_indicator continuous_one).comp track_cont
  have b := rotated_cont S u
  have p := row_limit S L (fun l => baseTest D l - (2:ℝ)^M * rotated S D l)
    (a.sub (continuous_const.mul b)) (fun l => (sub_le_self _ (mul_nonneg (by positivity)
      (integral_nonneg (fun g => Set.indicator_nonneg (fun _ _ => zero_le_one) _)))).trans
        (ind_le D (track l))) (C:=(2 * constant (cap d) h)) hm.le (k+1)
  have f : (∫ l, baseTest D l ∂(μ : Measure _)) = (before μ).real D := by
    rw [← integral_indicator_one (window_clopen u).2.measurableSet,before,
      integral_map (track_cont.measurable.aemeasurable)
        ((window_clopen u).continuous_indicator continuous_one).aestronglyMeasurable]
    rfl
  rw [integral_sub (compact_int a) ((compact_int b).const_mul _),integral_const_mul,
    f,rotation_integral S u] at p
  apply p
  filter_upwards [cheap_rows S u hm] with n r
  have v := fee_total (S.term n) S.pos (by have := (S.big n).1;omega) 1 (k+1)
    (fun i => (S.term n).r-i)
    (by intro a ha b hb;simp only [Finset.mem_coe,in_mid] at ha hb;dsimp;omega)
    (fun _ _ => Nat.sub_le _ _)
  rw [Nat.cast_one,one_mul] at v
  exact (Finset.sum_le_sum r).trans v

end PathLaw
end
end GS
