module

public import GS.RayPair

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

lemma indicator_avg {I : Type u} [Finite I] {Y : Type w} (D : Set Y) (f : I → Y) :
    avg (fun i => D.indicator (1 : Y → ℝ) (f i)) =
      (Nat.card (f ⁻¹' D) : ℝ) / Nat.card I := by
  classical
  let _ := Fintype.ofFinite I
  simp only [avg_eq,Set.indicator,Pi.one_apply,Finset.sum_boole,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

lemma average_count {I : Type u} {J : Type v} {Y : Type w} [Finite I] [Finite J] [Nonempty J]
    (D : Set Y) (f : I → Y) (g : I × J → Y) {b : ℕ}
    (m : Nat.card (f ⁻¹' D) * Nat.card J ≤ b * Nat.card (g ⁻¹' D)) :
    avg (fun i => D.indicator (1 : Y → ℝ) (f i)) ≤
      b * avg (fun i => avg (fun j => D.indicator (1 : Y → ℝ) (g (i,j)))) := by
  rw [← avg_pair (fun p => D.indicator (1 : Y → ℝ) (g p)),indicator_avg,indicator_avg,
    Nat.card_prod,Nat.cast_mul,mul_comm (Nat.card I:ℝ),← mul_div_assoc,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by exact_mod_cast (Nat.card_pos : 0 < Nat.card J))).mpr
  exact_mod_cast m

def baseTest (D : Set (Rays d)) (l : Line d) : ℝ := D.indicator 1 (track l)
def spinTest (D : Set (Rays d)) (l : Line d) (g : Joint S) : ℝ :=
  D.indicator 1 (apart S (l,g))
def rotated (D : Set (Rays d)) (l : Line d) : ℝ := ∫ g, spinTest S D l g ∂haar S

lemma spinTest_cont {D : Set (Rays d)} (u : Window k D) :
    Continuous (Function.uncurry (spinTest S D)) :=
  ((window_clopen u).continuous_indicator continuous_one).comp (apart_cont S)

lemma rotated_cont {D : Set (Rays d)} (u : Window k D) : Continuous (rotated S D) := by
  let _ := compact S
  unfold rotated
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=haar S) (spinTest_cont S u) isCompact_univ)

lemma compact_int {X : Type w} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ} (h : Continuous f) :
    Integrable f ν := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haar_avg {I : Type w} [Finite I] [Nonempty I] (v : I → Joint S) (f : Joint S → ℝ)
    (cf : Continuous f) {b : ℝ} (p : ∀ a : Joint S, avg (fun i => f (v i*a)) = b) :
    (∫ a, f a ∂haar S) = b := by
  let _ := Fintype.ofFinite I
  have t := congrArg (fun z : Joint S → ℝ => ∫ a, z a ∂haar S) (funext p)
  simp only [avg_eq,integral_div] at t
  rw [integral_finsetSum (f:=fun i a => f (v i * a)) _ (fun i _ => compact_int (cf.comp (continuous_const.mul continuous_id')))] at t
  simp only [integral_mul_left_eq_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,integral_const,
    probReal_univ,one_smul] at t
  rwa [mul_div_cancel_left₀ _ (by positivity : (Fintype.card I:ℝ) ≠ 0)] at t

end PathLaw
end
end GS
