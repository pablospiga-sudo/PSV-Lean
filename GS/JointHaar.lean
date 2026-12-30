module

public import GS.Stationarity
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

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

abbrev Joint := (ends S.H d).comap S.rho

lemma joint_co : CO (Joint S) := by
  have p := S.upstairs_open (anchorAt d false)
  have q := S.upstairs_open (anchorAt d true)
  exact ⟨p.1.inter_right q.1.isClosed,p.2.inter q.2⟩

instance jointCompact : CompactSpace (Joint S) :=
  (isCompact_iff_compactSpace (s:=(Joint S : Set S.HH))).mp (joint_co S).1

instance jointSecond : SecondCountableTopology (Joint S) := by
  let _ := S.topology.2.2.1
  exact IsEmbedding.subtypeVal.secondCountableTopology

instance jointMeas : MeasurableSpace (Joint S) := borel _
instance jointBorel : BorelSpace (Joint S) := ⟨rfl⟩

def entire : PositiveCompacts (Joint S) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
def haar := haarMeasure (entire S)
instance normalized : IsProbabilityMeasure (haar S) := ⟨haarMeasure_self (K₀:=entire S)⟩
instance trueHaar : IsHaarMeasure (haar S) := by unfold haar;infer_instance

instance rightHaar : IsMulRightInvariant (haar S) := by
  constructor;intro g
  have t := haarMeasure_unique (Measure.map (fun x => x*g) (haar S)) (entire S)
  change _ = (Measure.map (fun x => x*g) (haar S)) Set.univ • haar S at t
  rwa [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,Set.preimage_univ,
    measure_univ,one_smul] at t

def proj : Joint S →* ends S.H d :=
  ⟨⟨fun g => ⟨S.rho g.val,g.property⟩,rfl⟩,fun _ _ => rfl⟩

lemma proj_onto : Function.Surjective (proj S) := by
  intro g
  obtain ⟨a,t⟩ := S.rho_surj g.val
  exact ⟨⟨a,show S.rho a ∈ ends S.H d from t.symm ▸ g.property⟩,Subtype.ext t⟩

lemma turn : Continuous (fun z : Line d × Joint S => spin S (proj S z.2) z.1) := by
  refine Continuous.subtype_mk (f:=fun z : Line d × Joint S => (spin S (proj S z.2) z.1).val) ?_ _
  apply continuous_pi
  rintro (_|i)
  · change Continuous (fun z : Line d × Joint S => z.1.val none)
    exact (aux_coord (d := d)).comp (continuous_fst (Y:=↥(Joint S)))
  have v : Continuous (fun z : Line d × Joint S => ptMap (proj S z.2).val.val) :=
    (point_embedding _).continuous.comp
      (continuous_subtypeVal.comp (S.rho_cont.comp (continuous_subtypeVal.comp continuous_snd)))
  have u := (coord (d:=d) (i+0)).comp (continuous_fst (Y:=↥(Joint S)))
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold ContinuousAt
  rw [nhds_discrete (Pt (Node d)),tendsto_pure]
  have j := u.tendsto z
  rw [nhds_discrete (Pt (Node d))] at j
  have w := ((continuous_apply (site z.1 (i+0))).comp v).tendsto z
  rw [nhds_discrete (Pt (Node d))] at w
  filter_upwards [tendsto_pure.mp j,tendsto_pure.mp w] with a ha wa
  change (proj S a.2).val • site a.1 (i+0) = (proj S z.2).val • site z.1 (i+0)
  rw [show site a.1 (i+0) = site z.1 (i+0) from ha]
  exact wa

end PathLaw
end
end GS
