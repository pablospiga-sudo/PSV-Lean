module

public import PSV.Ultra
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Discrete

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
open Topology TopologicalSpace

variable {X : Type u} {Y : Type v}

def Pt (X : Type u) := X
instance : TopologicalSpace (Pt X) := ⊥
instance : DiscreteTopology (Pt X) := ⟨rfl⟩
instance [Countable X] : Countable (Pt X) := (inferInstance : Countable X)

def ptMap (p : Equiv.Perm X) (x : X) : Pt X := p x
scoped instance pointTop : TopologicalSpace (Equiv.Perm X) :=
  TopologicalSpace.induced ptMap inferInstance

lemma point_embedding (X : Type u) : IsEmbedding (ptMap (X := X)) :=
  ⟨⟨rfl⟩,fun _ _ h => Equiv.Perm.ext (congrFun h)⟩

scoped instance pointHaus : T2Space (Equiv.Perm X) := (point_embedding X).t2Space

scoped instance pointCount [Countable X] : SecondCountableTopology (Equiv.Perm X) :=
  (point_embedding X).secondCountableTopology

theorem point_conv {f : Y → Equiv.Perm X} {p : Equiv.Perm X} {l : Filter Y} :
    Tendsto f l (𝓝 p) ↔ ∀ x, ∀ᶠ i in l, f i x = p x := by
  rw [(point_embedding X).toIsInducing.tendsto_nhds_iff,tendsto_pi_nhds]
  apply forall_congr'
  intro x
  rw [nhds_discrete]
  change Filter.map (fun i => (ptMap (f i) x)) l ≤ pure (ptMap p x) ↔ _
  rw [le_pure_iff]
  rfl

lemma point_inv {f : Y → Equiv.Perm X} {p : Equiv.Perm X} {l : Filter Y}
    (h : Tendsto f l (𝓝 p)) : Tendsto (fun i => (f i)⁻¹) l (𝓝 p⁻¹) := by
  apply point_conv.mpr
  intro x
  filter_upwards [point_conv.mp h (p.symm x)] with i hi
  exact (f i).symm_apply_eq.mpr (by change x = (f i) (p.symm x); rw [hi,Equiv.apply_symm_apply])

scoped instance pointGroup : IsTopologicalGroup (Equiv.Perm X) where
  continuous_inv := continuous_iff_continuousAt.mpr fun _ => point_inv tendsto_id
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply point_conv.mpr
    intro x
    filter_upwards [point_conv.mp (continuous_fst.tendsto p) (p.2 x),
      point_conv.mp (continuous_snd.tendsto p) x] with q u v
    exact (congrArg q.1 v).trans u

lemma point_open (x y : X) : IsOpen {a : Equiv.Perm X | a x = y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  exact (point_conv.mp (Filter.tendsto_id : Tendsto id (𝓝 p) (𝓝 p)) x).mono fun _ e => e.trans h

lemma finite_orbit_limit (f : Y → Equiv.Perm X) (u : Ultrafilter Y)
    (fr : ∀ x, ∃ s : Set X, s.Finite ∧ ∀ᶠ i in (u : Filter Y), f i x ∈ s)
    (ba : ∀ x, ∃ s : Set X, s.Finite ∧ ∀ᶠ i in (u : Filter Y), (f i).symm x ∈ s) :
    ∃ p, Tendsto f (u : Filter Y) (𝓝 p) := by
  have pick (k : Y → X) (h : ∃ s : Set X, s.Finite ∧ ∀ᶠ i in (u : Filter Y), k i ∈ s) :
      ∃ y, ∀ᶠ i in (u : Filter Y), k i = y := by
    obtain ⟨s,t,m⟩ := h
    obtain ⟨y,_,e⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun y i => k i = y)
      t).mp (m.mono fun i h => ⟨_,h,rfl⟩)
    exact ⟨y,e⟩
  choose p hp using fun x => pick (fun i => f i x) (fr x)
  choose q hq using fun x => pick (fun i => (f i).symm x) (ba x)
  have l (x : X) : q (p x) = x := by
    obtain ⟨i,a,b⟩ := ((hp x).and (hq (p x))).exists
    rw [← b,← a,Equiv.symm_apply_apply]
  have r (x : X) : p (q x) = x := by
    obtain ⟨i,a,b⟩ := ((hq x).and (hp (q x))).exists
    rw [← b,← a,Equiv.apply_symm_apply]
  exact ⟨⟨p,q,l,r⟩,point_conv.mpr hp⟩

end
end PSV
