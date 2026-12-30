module

public import GS.NormalCompact

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]

class Clean (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  base : COBase G
  quiet : delta G = ⊥
  abelian : ∀ {A : Subgroup G}, LocN A → Ab A → A = ⊥

instance Series.bar_clean {d : Degrees} {h : ℕ} {c : PairCode d} (S : Series.{v} d h c) :
    Clean S.Bar := ⟨S.bar_base,S.bar_quiet,fun {_} => S.bar_no_ab⟩

omit [IsTopologicalGroup G] in
lemma LocN.cent (m : LocN A) : LocN (centralizer (A : Set G)) :=
  m.mono fun _ h => norm_cent h

lemma norm_qc (m : g ∈ normalizer (A : Set G)) : g ∈ normalizer (QC A : Set G) :=
  norm_iff.mpr (by rw [qc_conj,cj_id m])

omit [IsTopologicalGroup G] in
lemma cent_sub_qc : centralizer (A : Set G) ≤ QC A :=
  fun _ m => qc_iff.mpr (Eventually.of_forall fun _ h => (mem_centralizer_iff.mp m _ h).symm)

variable [Clean G]
lemma LocN.no_thin (m : LocN A) (d : Thin A) : A = ⊥ :=
  eq_bot_iff.mpr ((thin_quiet m d).trans_eq Clean.quiet)

omit [IsTopologicalGroup G] in
lemma LocN.center (m : LocN A) : mid A = ⊥ :=
  Clean.abelian (m.inf m.cent) (ab_mid _)

lemma LocN.trivial_qc (m : LocN A) : A ⊓ QC A = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a h
  obtain ⟨V,v,k⟩ := Clean.base _ (qc_iff.mp h.2)
  let E := A ⊓ V
  have n : LocN E := m.inf v.loc
  let D := A ⊓ centralizer (E : Set G)
  have th : Thin D := by
    filter_upwards [near_open v.2] with g hg l
    have z : g ∈ mid E := ⟨⟨l.1,hg⟩,l.2⟩
    rwa [n.center,Subgroup.mem_bot] at z
  have ma : a ∈ D := ⟨h.1,mem_centralizer_iff.mpr fun _ l => (k _ l.2 l.1).symm.eq⟩
  have e : D = ⊥ := (m.inf n.cent).no_thin th
  rwa [e,Subgroup.mem_bot] at ma

theorem LocN.dom (m : LocN A) (l : U ≤ normalizer (A : Set G)) :
    U ⊓ QC A = U ⊓ centralizer (A : Set G) := by
  refine le_antisymm (fun a h => ⟨h.1,mem_centralizer_iff.mpr fun b hb => ?_⟩)
    (inf_le_inf le_rfl cent_sub_qc)
  have z : ⁅a,b⁆ ∈ A ⊓ QC A := ⟨comm_of_norm (l h.1) hb,
    comm_in h.2 (norm_qc (le_normalizer hb))⟩
  rw [m.trivial_qc,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute] at z
  exact z.symm.eq

theorem LocN.closed_qc [T2Space G] (m : LocN A) : IsClosed (QC A : Set G) := by
  apply (QC A).isClosed_of_isLocallyClosedAt (one_mem _)
  apply isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
  refine ⟨(centralizer (A : Set G) : Set G),Set.isClosed_centralizer _,?_⟩
  have e := m.dom (le_refl (normalizer (A : Set G)))
  filter_upwards [m] with g hg
  exact ⟨fun h => (show g ∈ normalizer (A : Set G) ⊓ centralizer (A : Set G)
    from e ▸ (show g ∈ normalizer (A : Set G) ⊓ QC A from ⟨hg,h⟩)).2,fun h => cent_sub_qc h⟩

theorem near_orthogonal (n : LocN A) (m : LocN B) :
    Thin (A ⊓ B) ↔ NearLe B (QC A) := by
  constructor
  · intro h
    have e := (n.inf m).no_thin h
    filter_upwards [n] with b hb k
    apply qc_iff.mpr
    filter_upwards [m] with a ha l
    have z : ⁅b,a⁆ ∈ A ⊓ B := ⟨comm_of_norm hb l,comm_in k ha⟩
    rwa [e,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute] at z
  intro h
  filter_upwards [h] with g hg k
  have z : g ∈ A ⊓ QC A := ⟨k.1,hg k.2⟩
  rwa [n.trivial_qc,Subgroup.mem_bot] at z
end
end GS
