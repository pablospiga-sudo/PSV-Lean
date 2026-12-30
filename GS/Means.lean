module

public import GS.IndexChain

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

variable (a b n : ℕ)
lemma start_zero (r : a ≤ b) (l : Line d) : restricted S a b 0 l = 0 := by
  have t := (past_in S l b 0 0 le_rfl).trans (width_anti S _ r)
  rw [restricted,runCost,Nat.cast_zero,band_single,toll,relIndex_eq_one.mpr t]
  simp [lg]

lemma same_increment : increment S a a n = ordinary S a := by
  funext l
  have h := past_anti S l a (-(n:ℤ)) (r:=0) (by omega)
  unfold increment memory ordinary
  rw [inf_eq_right.mpr h]

lemma ordinary_int (μ : ProbabilityMeasure (Line d)) :
    Integrable (ordinary S a) (μ : Measure _) := by
  rw [← flat];exact increment_int S _ _ _ _

include L

lemma free_mean :
    Integrable (unrestricted S a n) (μ : Measure _) ∧
    (∫ l, unrestricted S a n l ∂(μ : Measure _)) =
      (∫ l, initial S a l ∂(μ : Measure _)) + ∑ j ∈ Finset.range n, ∫ l, immediate S a j l ∂(μ : Measure _) := by
  let _ := compact S
  apply expected_chain S L
  · intro l;rw [unrestricted,runCost,Nat.cast_zero,band_single];rfl
  · exact compact_int ((continuous_of_discreteTopology (f:=fun x : Pt (Node d) =>
      toll (width S a x) (S.upstairsK x))).comp (coord 0))
  · intro i;rw [← flat_fin];exact (truncated_cont S _ _ _ _).measurable
  · intro i;rw [← flat_fin];exact compact_int (truncated_cont S _ _ _ _)
  exact fun i l _ _ u => free_step S a i l u

lemma mixed_mean (r : a ≤ b) :
    Integrable (restricted S a b n) (μ : Measure _) ∧
    (∫ l, restricted S a b n l ∂(μ : Measure _)) =
      ∑ j ∈ Finset.range n, ∫ l, increment S a b j l ∂(μ : Measure _) := by
  simpa only [integral_zero,zero_add] using expected_chain S L n (restricted S a b) (increment S a b) (fun _ => 0)
    (start_zero S a b r) (integrable_const _) (increment_meas S _ _) (fun i => increment_int S _ _ i μ)
    (fun i l _ _ u => mixed_step S a b i l r u)

theorem exact_chain :
    (∫ l, restricted S a a n l ∂(μ : Measure _)) = n * beta S μ a := by
  rw [(mixed_mean S L a a n le_rfl).2]
  simp only [same_increment,Finset.sum_const,Finset.card_range,nsmul_eq_mul,beta]

theorem past_chain :
    (∫ l, toll (past S l a n) (past S l a 0) ∂(μ : Measure _)) = n * beta S μ a := by
  simp_rw [← restricted_self]
  exact exact_chain S L _ _

theorem finite_chain :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ l, unrestricted S a n l ∂(μ : Measure _))
      atTop (𝓝 (beta S μ a)) := by
  have v := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((∫ l, initial S a l ∂(μ : Measure _)))).add
    (approach S a μ).cesaro
  rw [zero_add] at v
  apply v.congr'
  exact Eventually.of_forall fun i => by dsimp only;rw [(free_mean S L a i).2,mul_add,div_eq_inv_mul]

end PathLaw
end
end GS
