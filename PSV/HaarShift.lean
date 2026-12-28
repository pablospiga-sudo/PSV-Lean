module

public import PSV.JointHaar

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d h i n j : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample
variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))
open scoped ENNReal
open Measure

def Stationary (μ : ProbabilityMeasure (Line d)) (j : ℤ) :=
  ∀ (T : Node d → S.H) (t : ∀ l : Line d, T (site l j) • site l j = root d)
    (f : Line d → ℝ≥0∞), Measurable f →
      (∫⁻ l, ∫⁻ k, f (spin S (proj S k) (center S j T t l)) ∂haar S ∂(μ : Measure _)) =
        ∫⁻ l, f l ∂(μ : Measure _)

lemma indistinguishable (j : ℤ) (T U : Node d → S.H) (t u)
    (f : Line d → ℝ≥0∞) (l : Line d) :
    (∫⁻ k, f (spin S (proj S k) (center S j T t l)) ∂haar S) =
      ∫⁻ k, f (spin S (proj S k) (center S j U u l)) ∂haar S := by
  let y := site l j
  have g : T y * (U y)⁻¹ ∈ S.K o := by
    apply mem_stabilizer_iff.mpr
    rw [mul_smul,show (U y)⁻¹ • o = y from inv_smul_eq_iff.mpr (u l).symm]
    exact t l
  obtain ⟨a,ha⟩ := proj_onto S ⟨_,g⟩
  rw [← lintegral_mul_right_eq_self (μ:=haar S)
    (fun k => f (spin S (proj S k) (center S j U u l))) a]
  apply lintegral_congr
  intro k
  congr 1;apply Subtype.ext;funext i
  change site _ i = site _ i
  rw [spin_site,spin_site,map_mul,ha]
  change (proj S k).val • T y • site l (i+j) =
    ((proj S k).val * (T y*(U y)⁻¹)) • U y • site l (i+j)
  rw [mul_smul,mul_smul,inv_smul_smul]

include m
lemma mixed {j : ℤ} {U : Node d → S.H} {u}
    (b : MeasurePreserving (center S j U u) (μ : Measure _) μ) : Stationary S μ j := by
  intro T t f hf
  simp_rw [indistinguishable S j T U t u f]
  have co : Continuous (fun z : Line d × Joint S =>
      spin S (proj S z.2) (center S j U u z.1)) :=
    (turn S).comp (((centered S j U u).comp continuous_fst).prodMk continuous_snd)
  rw [lintegral_lintegral_swap (μ:=(μ : Measure _)) (ν:=haar S)
    (f:=fun l k => f (spin S (proj S k) (center S j U u l))) (hf.comp co.measurable).aemeasurable]
  have h (k : Joint S) :
      (∫⁻ l, f (spin S (proj S k) (center S j U u l)) ∂(μ : Measure _)) =
        ∫⁻ l, f l ∂(μ : Measure _) :=
    ((spin_invariant S m (proj S k)).comp b).lintegral_comp hf
  simp_rw [h]
  rw [lintegral_const,measure_univ,mul_one]

theorem stationary : Stationary S μ 1 ∧ Stationary S μ (-1) := by
  obtain ⟨R,r⟩ := reversal S
  exact ⟨mixed S m (shift_invariant S m r),mixed S m (reverse_invariant S m r)⟩

end PathLaw
end
end PSV
