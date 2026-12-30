module

public import GS.HaarShift
public import GS.Positive

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample
variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))
open scoped ENNReal
open Measure

include m in
theorem window_limit (l : Line d) (k : ℕ) :
    Tendsto (fun n => ((trials S n : Measure _).real {a | Agree k a l})) along
      (𝓝 ((μ : Measure _).real {a | Agree k a l})) := by
  let _ := compact S
  let E := {a | Agree k a l}
  have t := cylinder k l
  have b : Continuous (E.indicator (fun _ => (1:ℝ))) :=
    continuous_indicator (by rw [show frontier E = ∅ from t.frontier_eq];simp) continuous_const.continuousOn
  have u := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace b m
  have eq (ν : ProbabilityMeasure (Line d)) :
      (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂(ν : Measure _)) = (ν : Measure _).real E := by
    rw [integral_indicator (show MeasurableSet E from t.2.measurableSet),setIntegral_const]
    simp
  simp_rw [eq] at u
  exact u

def exposed (r k i : ℕ) : ℝ := if i < k ∨ r < i+k then 1 else 0

lemma edges_probability (r k : ℕ) :
    avg (fun i : Fin (r+1) => exposed r k i.val) ≤ 2*(k:ℝ) / ((r+1:ℕ):ℝ) := by
  rw [avg_range]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have a (i) : |exposed r k i| ≤ 1 := by unfold exposed;split <;> simp
  by_cases b : 2*k ≤ r+1
  · have u := edges (exposed r k) b (le_refl 0) a (by
      intro i l v;rw [exposed,ite_eq_right (by omega),abs_zero])
    simp only [mul_zero,zero_add,mul_one] at u
    exact (le_abs_self _).trans u
  have f := Finset.sum_le_sum (s:=Finset.range (r+1)) fun i _ => (le_abs_self _).trans (a i)
  apply f.trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : r+1 ≤ 2*k)

theorem uniform_quotient {G : Type w} [Group G] [Finite G] (π : Joint S →* G)
    (onto : Function.Surjective π) (m : ∀ b, MeasurableSet {a | π a = b}) (b : G) :
    (Nat.card G : ℝ≥0∞) * haar S {a | π a = b} = 1 := by
  let _ := Fintype.ofFinite G
  let E (g : G) := {a | π a = g}
  have eq (g : G) : haar S (E g) = haar S (E b) := by
    obtain ⟨k,h⟩ := onto (b*g⁻¹)
    have t : E g = (fun a => k*a) ⁻¹' E b := by
      ext a
      change π a = g ↔ π (k*a) = b
      rw [map_mul,h,mul_assoc,mul_eq_left,inv_mul_eq_one,eq_comm]
    rw [t,measure_preimage_mul]
  have u : ⋃ g, E g = Set.univ := Set.eq_univ_of_forall fun a => Set.mem_iUnion.mpr ⟨π a,rfl⟩
  have p : Pairwise (Function.onFun Disjoint E) := by
    intro x y h
    exact Set.disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a) b)
  have q := measure_iUnion (μ:=haar S) p m
  rw [u,measure_univ,tsum_fintype] at q
  simp_rw [eq] at q
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at q
  rw [Nat.card_eq_fintype_card]
  exact q.symm

include m in
theorem shift_test {j : ℤ} (hj : j = 1 ∨ j = -1) (f w : Line d → ℝ≥0∞)
    (hf : Measurable f)
    (transport : ∀ (l : Line d) (a : S.HH) (v : Line d),
      (∀ i : ℤ, site v i = S.rho a • site l (i+j)) → w l = f v) :
    (∫⁻ l, w l ∂(μ : Measure _)) = ∫⁻ l, f l ∂(μ : Measure _) := by
  obtain ⟨R,r⟩ := reversal S
  rcases hj with rfl|rfl
  · have eq (l : Line d) : w l = f (forward S r l) := by
      obtain ⟨a,h⟩ := S.rho_surj (R (kind l) (site l 1) (ticket l))
      exact transport l a _ fun i => by rw [h,forward_site]
    simp_rw [eq]
    exact (shift_invariant S m r).lintegral_comp hf
  have eq (l : Line d) : w l = f (backward S r l) := by
    obtain ⟨a,h⟩ := S.rho_surj ((R (!(kind l)) (ticket l) (site l (-1)))⁻¹)
    exact transport l a _ fun i => by rw [h,backward_site]
  simp_rw [eq]
  exact (reverse_invariant S m r).lintegral_comp hf
end PathLaw
end
end GS
