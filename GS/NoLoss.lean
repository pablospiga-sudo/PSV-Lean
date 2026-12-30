module

public import GS.WidthLoss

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

variable (b : ℕ)

lemma final_meas : Measurable (finalCost S b) :=
  measurable_of_tendsto_metrizable (fun j => increment_meas S 0 b j)
    (tendsto_pi_nhds.mpr fun l => final_lim S b l)

lemma final_int (μ : ProbabilityMeasure (Line d)) :
    Integrable (finalCost S b) (μ : Measure _) := by
  apply (ordinary_int S 0 μ).mono' (final_meas S b).aestronglyMeasurable
  refine Eventually.of_forall fun l => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ finalCost S b l from lg_nonneg _)]
  exact no_growth S b l

lemma lg_inj {x y : ℕ} (a : x ≠ 0) (c : y ≠ 0) (e : lg x = lg y) : x = y := by
  have t := (div_left_inj₀ logtwo.ne').mp e
  have v := Real.log_injOn_pos (show (x:ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by exact_mod_cast Nat.pos_of_ne_zero a))
    (show (y:ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by exact_mod_cast Nat.pos_of_ne_zero c)) t
  exact_mod_cast v

include L

lemma no_loss_mean : (∫ l, finalCost S b l ∂(μ : Measure _)) = beta S μ 0 := by
  have h := tendsto_integral_of_dominated_convergence _
    (fun j => (increment_meas S 0 b j).aestronglyMeasurable) (cap_int S 0 μ)
    (fun j => Eventually.of_forall fun l => next_bound S 0 l (memory_le S 0 b j l))
    (Eventually.of_forall fun l => final_lim S b l)
  have f := mixed_limit S L b
  simp_rw [(mixed_mean S L 0 b _ (Nat.zero_le _)).2] at f
  exact tendsto_nhds_unique h.cesaro f

theorem no_loss :
    ∀ᵐ l ∂(μ : Measure _), ∃ j, remaining S b j l = branches S l := by
  let f := ordinary S 0 - finalCost S b
  have e : f =ᵐ[(μ : Measure _)] 0 := by
    have i := ordinary_int S 0 μ
    have j := final_int S b μ
    apply (integral_eq_zero_iff_of_nonneg (f:=f)
      (fun l => sub_nonneg.mpr (no_growth S b l)) (i.sub j)).mp
    unfold f
    rw [integral_sub' i j,no_loss_mean S L b]
    exact sub_self _
  filter_upwards [e] with l h
  obtain ⟨j,r⟩ := attained S b l
  have v : ordinary S 0 l = finalCost S b l := sub_eq_zero.mp h
  rw [finalCost,← r] at v
  exact ⟨j,lg_inj (remain_pos S b j l) (branches_pos S l) v.symm⟩

theorem quantifiers :
    ∀ᵐ l ∂(μ : Measure _), ∀ b : ℕ, ∃ j, remaining S b j l = branches S l :=
  ae_all_iff.mpr (no_loss S L)

theorem good_line :
    ∃ l : Line d, tail S l (-1) = tail S l 1 ∧ (tail S l 1).Infinite ∧
      IsOpen (guardSet S (tail S l 1) : Set S.HH) ∧ branches S l ≠ 1 ∧
      ∀ b : ℕ, ∃ j, remaining S b j l = branches S l := by
  by_contra v
  have e : ordinary S 0 =ᵐ[(μ : Measure _)] 0 := by
    filter_upwards [section_nine S L,section_ten S L,quantifiers S L] with l a p q
    have h : branches S l = 1 := by
      by_contra t;exact v ⟨l,a.1,a.2,p,t,q⟩
    change lg (branches S l) = 0
    rw [h];simp [lg]
  have w := positive_rate S L
  rw [beta,integral_congr_ae e] at w
  simp at w

end PathLaw
end
end GS
