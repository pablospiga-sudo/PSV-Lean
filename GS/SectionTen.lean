module

public import GS.RayMatch

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 420000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

def guardSet (T : Set S.D) : Subgroup S.HH where
  carrier := {g | g ∈ Joint S ∧ ∀ z, z ∈ T ↔ S.rot g z ∈ T}
  one_mem' := ⟨one_mem _,fun _ => Iff.rfl⟩
  mul_mem' := fun {a b} x y => ⟨mul_mem x.1 y.1,fun z => (y.2 z).trans (x.2 _)⟩
  inv_mem' := fun {a} h => ⟨inv_mem h.1,fun z => by
    have e := h.2 (S.rot a⁻¹ z);rw [S.rot_cancel] at e;exact e.symm⟩

def nullMatch : Set (Rays d) := {x | 1 ∈ solutions S x ∧ haar S (solutions S x) = 0}

lemma null_meas : MeasurableSet (nullMatch S) := by
  have t : Measurable (fun x => haar S (solutions S x)) := measurable_measure_prodMk_left (match_meas S)
  exact ((match_meas S).preimage (measurable_id.prodMk (measurable_const (a:=(1:Joint S))))).inter
    (measurableSet_eq_fun t measurable_const)

lemma rotated_null (μ : ProbabilityMeasure (Line d)) : after S μ (nullMatch S) = 0 := by
  rw [after,Measure.map_apply (apart_cont S).measurable (null_meas S),
    Measure.prod_apply ((null_meas S).preimage (apart_cont S).measurable)]
  have z (l : Line d) : haar S (Prod.mk l ⁻¹' (apart S ⁻¹' nullMatch S)) = 0 := by
    by_cases h : haar S (solutions S (track l)) = 0
    · refine measure_mono_null (fun a m => ?_) h
      have v : 1 ∈ solutions S (apart S (l,a)) := m.1
      rwa [match_shift,Set.mem_preimage,one_mul] at v
    have e : Prod.mk l ⁻¹' (apart S ⁻¹' nullMatch S) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro a m
      have w : haar S (solutions S (apart S (l,a))) = 0 := m.2
      rw [match_shift,measure_preimage_mul_right] at w
      exact h w
    rw [e,measure_empty]
  simp only [z,lintegral_zero]

lemma guard_open (l : Line d) (e : tail S l (-1) = tail S l 1)
    (b : (track l) ∉ nullMatch S) : IsOpen (guardSet S (tail S l 1) : Set S.HH) := by
  have eq (a : Joint S) : a ∈ solutions S (track l) ↔ a.val ∈ guardSet S (tail S l 1) := by
    change (∀ z, z ∈ tail S l 1 ↔ S.rot a.val z ∈ tail S l (-1)) ↔
      a.val ∈ Joint S ∧ ∀ z, z ∈ tail S l 1 ↔ S.rot a.val z ∈ tail S l 1
    rw [e,and_iff_right a.property]
  have p : 0 < haar S (solutions S (track l)) :=
    pos_iff_ne_zero.mpr fun h => b ⟨(eq 1).mpr (one_mem _),h⟩
  have m : MeasurableSet (solutions S (track l)) :=
    (match_meas S).preimage (f:=Prod.mk (track l)) (measurable_const.prodMk measurable_id)
  let _ : (haar S).InnerRegular := by unfold haar;infer_instance
  have f := Measure.div_mem_nhds_one_of_haar_pos (haar S) _ m p
  have x : IsOpen (Joint S : Set S.HH) := (joint_co S).2
  apply Subgroup.isOpen_of_mem_nhds
  apply mem_of_superset (x.isOpenMap_subtypeVal.image_mem_nhds f)
  rintro _ ⟨a,t,rfl⟩
  obtain ⟨g,u,k,v,rfl⟩ := Set.mem_div.mp t
  exact (guardSet S _).div_mem ((eq g).mp u) ((eq k).mp v)

include L in
theorem section_ten :
    ∀ᵐ l ∂(μ : Measure _), IsOpen (guardSet S (tail S l 1) : Set S.HH) := by
  have v := ray_ac S L (rotated_null S μ)
  rw [before,Measure.map_apply track_cont.measurable (null_meas S)] at v
  filter_upwards [recurrence S L,ae_iff.mpr (show (μ : Measure _) {l : Line d | ¬ (track l) ∉ nullMatch S} = 0
    from by simp only [not_not];exact v)] with l e b
  exact guard_open S l e b

end PathLaw
end
end GS
