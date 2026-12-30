module

public import GS.Compact
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series
open Topology TopologicalSpace

def rho : S.HH →* S.H where
  toFun a := ⟨a.val.1,⟨a.val,a.property,rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rho_surj : Function.Surjective S.rho := by
  rintro ⟨p,a,m,rfl⟩
  exact ⟨⟨a,m⟩,rfl⟩

theorem rho_cont : Continuous S.rho :=
  (continuous_fst.comp continuous_subtypeVal).subtype_mk _

theorem rho_closed : IsClosedMap S.rho := by
  intro K hK
  have t := (S.closed S.all).isClosedMap_subtypeVal K hK
  have b := S.image_closed S.all _ t (by rintro _ ⟨a,_,rfl⟩; exact a.property)
  have e : S.rho '' K = Subtype.val ⁻¹' (Prod.fst '' (Subtype.val '' K)) := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.val,⟨b,hb,rfl⟩,rfl⟩
    rintro ⟨_,⟨b,hb,rfl⟩,e⟩
    exact ⟨b,hb,Subtype.ext e⟩
  rw [e]
  exact b.preimage continuous_subtypeVal

theorem rho_open : IsOpenMap S.rho := by
  intro U hU
  have sat : IsOpen (S.rho ⁻¹' (S.rho '' U)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,e⟩
    let k := x⁻¹*y
    have a : S.rho k = 1 := by unfold k; rw [map_mul,map_inv,e,inv_mul_cancel]
    have m : x*k ∈ U := by simpa [k] using hy
    filter_upwards [((continuous_id.mul (continuous_const (y := k))).tendsto x)
      (hU.mem_nhds m)] with z hz
    exact ⟨z*k,hz,by rw [map_mul,a,mul_one]⟩
  rw [← isClosed_compl_iff,← Set.image_preimage_eq (S.rho '' U)ᶜ S.rho_surj]
  exact S.rho_closed _ sat.isClosed_compl

theorem kernel_compact : IsCompact (S.rho.ker : Set S.HH) := by
  rw [IsEmbedding.subtypeVal.toIsInducing.isCompact_iff]
  apply (S.compact S.all (root d) (root d)).of_isClosed_subset
  · exact (S.closed S.all).isClosedMap_subtypeVal _ (isClosed_singleton.preimage S.rho_cont)
  rintro _ ⟨a,m,rfl⟩
  have t : a.val.1 = 1 := congrArg Subtype.val (show S.rho a = 1 from m)
  exact ⟨a.property,by rw [t];rfl⟩

theorem AA_open : IsOpen {a : S.HH | a.val ∈ S.AA} := by
  let _ : (S.AA.subgroupOf S.HH).FiniteIndex :=
    finiteIndex_iff.mpr S.joint_index.1.ne'
  exact (S.AA.subgroupOf S.HH).isOpen_of_isClosed_of_finiteIndex
    ((S.closed S.small).preimage continuous_subtypeVal)

theorem H₀_open : IsOpen {a : S.H | a.val ∈ S.H₀} := by
  let _ : (S.H₀.subgroupOf S.H).FiniteIndex := finiteIndex_iff.mpr S.view_index.1.ne'
  exact (S.H₀.subgroupOf S.H).isOpen_of_isClosed_of_finiteIndex
    ((S.view_closed S.small).preimage continuous_subtypeVal)

lemma compact_open_vertex (x : Node d) :
    IsCompact {a : S.HH | a.val.1 x = x} ∧ IsOpen {a : S.HH | a.val.1 x = x} ∧
    IsCompact {a : S.H | a.val x = x} ∧ IsOpen {a : S.H | a.val x = x} := by
  refine ⟨?_,(point_open x x).preimage (continuous_fst.comp continuous_subtypeVal),
    ?_,(point_open x x).preimage continuous_subtypeVal⟩
  · rw [IsEmbedding.subtypeVal.toIsInducing.isCompact_iff]
    convert S.compact S.all x x using 1
    ext a
    exact ⟨by rintro ⟨b,m,rfl⟩; exact ⟨b.property,m⟩, fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩⟩
  rw [IsEmbedding.subtypeVal.toIsInducing.isCompact_iff]
  convert S.view_compact S.all x x using 1
  ext a
  exact ⟨by rintro ⟨b,m,rfl⟩; exact ⟨b.property,m⟩, fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩⟩

def neighbourhood (x : Node d) (t : ℕ) :=
  {a : S.H | a.val ∈ S.H₀ ∧ ∀ y ∈ disk x t, a.val y = y}

theorem neighbourhood_base (x : Node d) (U : Set S.H) :
    U ∈ 𝓝 (1 : S.H) ↔ ∃ t, S.neighbourhood x t ⊆ U := by
  constructor
  · intro h
    by_contra! no
    have ex (i : ℕ) : ∃ a : S.H, a ∈ S.neighbourhood x i ∧ a ∉ U :=
      Set.not_subset.mp (no i)
    choose a b e using ex
    have t : Tendsto a atTop (𝓝 1) := by
      apply IsEmbedding.subtypeVal.toIsInducing.tendsto_nhds_iff.mpr
      exact point_conv.mpr fun y => (eventually_ge_atTop ((tree d).dist x y)).mono
        fun i m => (b i).2 y m
    obtain ⟨i,m⟩ := (t.eventually h).exists
    exact e i m
  rintro ⟨t,h⟩
  apply mem_of_superset _ h
  have b : ∀ᶠ a : S.H in 𝓝 1, a.val ∈ S.H₀ :=
    S.H₀_open.mem_nhds (show (1 : S.H).val ∈ S.H₀ from one_mem _)
  exact b.and ((eventually_all_finite (S.disk_fin _ _)).mpr fun y _ =>
    point_conv.mp (continuous_subtypeVal.tendsto (1 : S.H)) y)

theorem nondiscrete : ¬ DiscreteTopology S.H := by
  intro h
  obtain ⟨t,b⟩ := (S.neighbourhood_base (root d) {1}).mp (by rw [nhds_discrete];simp)
  obtain ⟨a,m,f,z,_,ne⟩ := S.strict_ball (root d) t
  let v : S.H := ⟨a.1,⟨a,S.le_all _ m,rfl⟩⟩
  have k : v = 1 := b (show v ∈ S.neighbourhood _ _ from ⟨⟨a,m,rfl⟩,f⟩)
  exact ne (congrArg (fun w : S.H => w.val z) k)

end Series
end
end GS
