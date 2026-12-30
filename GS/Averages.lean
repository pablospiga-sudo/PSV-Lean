module

public import GS.UniformPath
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open MeasureTheory
open scoped ENNReal
variable {I : Type u} {J : Type v} [Finite I] [Finite J] {X : Type w} [MeasurableSpace X]

def avg (f : I → ℝ) : ℝ :=
  let _ := Fintype.ofFinite I
  (∑ i, f i) / (Nat.card I : ℝ)

lemma avg_eq [a : Fintype I] (f : I → ℝ) : avg f = (∑ i, f i) / (Fintype.card I : ℝ) := by
  unfold avg
  rw [Nat.card_eq_fintype_card]
  rw [show Fintype.ofFinite I = a from Subsingleton.elim _ _]

lemma reindex (e : I ≃ J) (f : J → ℝ) : avg (fun i => f (e i)) = avg f := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [avg_eq,avg_eq,e.sum_comp,Fintype.card_congr e]

lemma avg_pair (f : I × J → ℝ) : avg f = avg (fun i => avg (fun j => f (i,j))) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  simp only [avg_eq,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

lemma avg_swap (f : I × J → ℝ) : avg f = avg (fun j => avg (fun i => f (i,j))) :=
  (reindex (Equiv.prodComm J I) f).symm.trans (avg_pair _)

lemma avg_range (f : ℕ → ℝ) (r : ℕ) :
    avg (fun i : Fin r => f i.val) = (∑ i ∈ Finset.range r, f i) / (r : ℝ) := by
  rw [avg_eq,Fin.sum_univ_eq_sum_range,Fintype.card_fin]

variable [Nonempty I]
omit [Nonempty I] in
lemma avg_mono {f g : I → ℝ} (e : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  let _ := Fintype.ofFinite I
  rw [avg_eq,avg_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => e i) (Nat.cast_nonneg _)

lemma avg_const (c : ℝ) : avg (fun _ : I => c) = c := by
  let _ := Fintype.ofFinite I
  have p : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ p]

lemma avg_lower {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ avg f :=
  (avg_const (I:=I) a).symm.le.trans (avg_mono h)

lemma avg_error {f g : I → ℝ} {a : ℝ} (h : ∀ i, |f i - g i| ≤ a) : |avg f - avg g| ≤ a := by
  let _ := Fintype.ofFinite I
  rw [avg_eq,avg_eq,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ _)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [← avg_eq]
  exact (avg_mono h).trans (avg_const a).le

def empirical (f : I → X) : ProbabilityMeasure X := by
  let _ := Fintype.ofFinite I
  refine ⟨(Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (f i),⟨?_⟩⟩
  rw [smul_apply,sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem empirical_integral [MeasurableSingletonClass X] (g : X → ℝ) (f : I → X) :
    (∫ x, g x ∂(empirical f : Measure X)) = avg (fun i => g (f i)) := by
  let _ := Fintype.ofFinite I
  change (∫ x, g x ∂((Fintype.card I : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (f i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    avg_eq]
  simp [div_eq_inv_mul]
end PathLaw
end
end GS
