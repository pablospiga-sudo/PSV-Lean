module

public import GS.Endpoint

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

variable (b j n : ℕ) (l : Line d)

def branches := (width S 0 (site l 1)).relIndex (past S l 0 0)
def remaining := (width S 0 (site l 1)).relIndex (memory S 0 b j l)
def finalSize := sSup (Set.range fun j => remaining S b j l)
def finalCost := lg (finalSize S b l)

lemma branches_pos : branches S l ≠ 0 :=
  compact_index (past_compact S l 0 0) (width_co S _ _).2

lemma branches_bound : branches S l ≤ cap d := by
  obtain ⟨i,e⟩ := (frozen S (site l 0) (site l 1)).exists
  have t := relIndex_le_of_le_right (past_root S 0 l)
    (compact_index (S.upstairs_open (site l 0)).1 (width_co S 0 (site l 1)).2)
  rw [width_zero,base_subdegree,← e] at t
  rw [branches,width_zero]
  exact t.trans ((S.term i).D.subdegree (by rw [← dist_eq_one_iff_adj,site_root];rfl))

lemma remain_pos : remaining S b j l ≠ 0 :=
  toll_ne (branches_pos S l) (show memory S 0 b j l ≤ past S l 0 0 from inf_le_right)

lemma remain_le : remaining S b j l ≤ branches S l :=
  relIndex_le_of_le_right inf_le_right (branches_pos S l)

lemma remain_mono : Monotone fun j => remaining S b j l := by
  intro i j h
  exact relIndex_le_of_le_right
    (inf_le_inf_right _ (past_anti S l b (-(j:ℤ)) (r:= -(i:ℤ)) (by omega))) (remain_pos S b j l)

lemma attained : ∃ j, remaining S b j l = finalSize S b l :=
  Nat.sSup_mem (Set.range_nonempty _) ⟨branches S l,by rintro _ ⟨i,rfl⟩;exact remain_le S b i l⟩

lemma final_stable : ∀ᶠ j in atTop, remaining S b j l = finalSize S b l := by
  obtain ⟨i,e⟩ := attained S b l
  filter_upwards [eventually_ge_atTop i] with j h
  exact le_antisymm (le_csSup (show BddAbove (Set.range fun a => remaining S b a l) from
    ⟨branches S l,by rintro _ ⟨a,rfl⟩;exact remain_le S b a l⟩) (Set.mem_range_self j))
    (e.ge.trans (remain_mono S b l h))

lemma final_lim : Tendsto (fun j => increment S 0 b j l) atTop (𝓝 (finalCost S b l)) :=
  tendsto_nhds_of_eventually_eq ((final_stable S b l).mono fun _ e => congrArg lg e)

lemma no_growth : finalCost S b l ≤ ordinary S 0 l := by
  obtain ⟨i,e⟩ := attained S b l
  rw [finalCost,← e]
  exact lg_mono (Nat.pos_of_ne_zero (remain_pos S b i l)) (remain_le S b i l)

lemma loss_bound :
    unrestricted S 0 n l - (unrestricted S b n l - restricted S b b n l) ≤ restricted S 0 b n l := by
  have e := toll_comparison (band_anti S l 0 n (Nat.zero_le b)) (past_root S b l)
    (compact_index (S.upstairs_open (site l 0)).1 (band_open S _ _ _ _))
  unfold unrestricted restricted runCost
  linarith

include L
lemma loss_integral :
    (∫ l, unrestricted S 0 n l ∂(μ : Measure _)) -
      ((∫ l, unrestricted S b n l ∂(μ : Measure _)) - n * beta S μ b) ≤
        (∫ l, restricted S 0 b n l ∂(μ : Measure _)) := by
  have x := (free_mean S L 0 n).1
  have y := (free_mean S L b n).1
  have z := (mixed_mean S L b b n le_rfl).1
  have yz : Integrable (fun l => unrestricted S b n l - restricted S b b n l) (μ : Measure _) := y.sub z
  rw [← exact_chain S L b n,← integral_sub y z,← integral_sub x yz]
  exact integral_mono (x.sub (y.sub z)) (mixed_mean S L 0 b n (Nat.zero_le _)).1
    (fun l => loss_bound S b n l)

lemma mixed_limit :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ l, restricted S 0 b n l ∂(μ : Measure _))
      atTop (𝓝 (beta S μ 0)) := by
  have a := (finite_chain S L 0).sub ((finite_chain S L b).sub
    (tendsto_const_nhds (x:=beta S μ b)))
  rw [sub_self,sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a (finite_chain S L 0) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n p
    have e := mul_le_mul_of_nonneg_left (loss_integral S L b n) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [mul_sub,mul_sub,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)] at e
  exact Eventually.of_forall fun i => mul_le_mul_of_nonneg_left
    (integral_mono (mixed_mean S L 0 b i (Nat.zero_le _)).1 (free_mean S L 0 i).1
      (fun l => toll_mono (past_root S b l)
        (compact_index (S.upstairs_open (site l 0)).1 (band_open S _ _ _ _)))) (by positivity)

end PathLaw
end
end GS
