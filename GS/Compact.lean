module

public import GS.Labels
public import PSV.PermTopology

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

theorem closed (B : S.Parts) : IsClosed (S.joint B : Set S.Pair) := by
  apply isClosed_iff_ultrafilter.mpr
  intro a u h m
  have E : Tendsto id (u : Filter S.Pair) (𝓝 a) := tendsto_id.mono_right h
  have e (k : S.Test) (l : S.passes a k) : ∀ᶠ b in (u : Filter S.Pair), S.passes b k := by
    rcases k with ⟨x,y⟩|⟨z,w⟩
    · exact (point_conv.mp ((continuous_fst.tendsto a).comp E) x).mono fun _ v => v.trans l
    exact (point_conv.mp ((continuous_snd.tendsto a).comp E) z).mono fun _ v => v.trans l
  apply S.recognize B
  intro t r
  have v : ∀ᶠ b in (u : Filter S.Pair), b ∈ S.joint B := m
  exact (v.and ((eventually_all_finite t.finite_toSet).mpr (fun k h => e k (r k h)))).exists

def slice (B : S.Parts) (x y : Node d) := {a ∈ S.joint B | a.1 x = y}

theorem compact (B : S.Parts) (x y : Node d) : IsCompact (S.slice B x y) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro u h
  have m : ∀ᶠ a in (u : Filter S.Pair), a ∈ S.slice B x y := le_principal_iff.mp h
  have near {x y : Node d} (a : S.Pair) (b : a ∈ S.slice B x y) (z : Node d) :
      a.1 z ∈ disk y ((tree d).dist x z) := by
    have e := S.distance (S.le_all B b.1) x z
    rw [b.2] at e
    exact e.le
  let bound (y : Node d) (i : ℕ) := {z : S.D | z.val ∈ S.F y i}
  have fin (y : Node d) (i : ℕ) : (bound y i).Finite :=
    Set.Finite.preimage (f := fun b : S.D => b.val) Subtype.val_injective.injOn
      (Set.finite_coe_iff.mpr (inferInstance : Finite (S.F y i)))
  have carry {x y : Node d} {a : S.Pair} (b : a ∈ S.slice B x y)
      (z : S.D) {i : ℕ} (r : z.val ∈ S.F x i) : a.2 z ∈ bound y i := by
    have e := (S.act_named (S.le_all B b.1) x i z).1.mp r
    rw [b.2] at e
    exact e
  have back {a : S.Pair} (b : a ∈ S.slice B x y) : a⁻¹ ∈ S.slice B y x :=
    ⟨inv_mem b.1,a.1.symm_apply_eq.mpr b.2.symm⟩
  obtain ⟨p,hp⟩ := finite_orbit_limit Prod.fst u
    (fun z => ⟨_,S.disk_fin _ _,m.mono fun a h => near a h z⟩)
    (fun z => ⟨_,S.disk_fin _ _,m.mono fun a h => near a⁻¹ (back h) z⟩)
  obtain ⟨q,hq⟩ := finite_orbit_limit Prod.snd u
    (fun z => by
      obtain ⟨i,e⟩ := (S.at_F x).mp z.property
      exact ⟨_,fin y i,m.mono fun _ k => carry k z e⟩)
    (fun z => by
      obtain ⟨i,e⟩ := (S.at_F y).mp z.property
      exact ⟨_,fin x i,m.mono fun _ k => carry (back k) z e⟩)
  have lim : Tendsto id (u : Filter S.Pair) (𝓝 (p,q)) := hp.prodMk_nhds hq
  obtain ⟨a,r,s⟩ := (m.and (point_conv.mp hp x)).exists
  exact ⟨(p,q),⟨(S.closed B).mem_of_tendsto lim (m.mono (fun _ z => z.1)),s.symm.trans r.2⟩,
    tendsto_id'.mp lim⟩

theorem image_closed (B : S.Parts) (K : Set S.Pair) (k : IsClosed K)
    (sub : K ⊆ S.joint B) : IsClosed (Prod.fst '' K) := by
  apply isClosed_iff_ultrafilter.mpr
  intro p u h m
  let x := root d
  have a : ∀ᶠ q in (u : Filter (Equiv.Perm (Node d))), q x = p x :=
    h ((point_open x (p x)).mem_nhds (show p ∈ _ from rfl))
  have b : ∀ᶠ q in (u : Filter (Equiv.Perm (Node d))), q ∈ Prod.fst '' K := m
  have t := ((S.compact B x (p x)).inter_right k).image continuous_fst
  obtain ⟨l,hl,e⟩ := t.isClosed.mem_of_tendsto (tendsto_id.mono_right h)
    ((b.and a).mono (by
      rintro _ ⟨⟨q,hq,rfl⟩,eq⟩
      exact ⟨q,⟨⟨sub hq,eq⟩,hq⟩,rfl⟩))
  exact ⟨l,hl.2,e⟩

theorem view_closed (B : S.Parts) : IsClosed (S.view B : Set (Equiv.Perm (Node d))) :=
  S.image_closed B _ (S.closed B) le_rfl

theorem view_compact (B : S.Parts) (x y : Node d) :
    IsCompact {a ∈ S.view B | a x = y} := by
  have e : {a ∈ S.view B | a x = y} = Prod.fst '' S.slice B x y := by
    ext a
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,e⟩
      exact ⟨b,⟨hb,e⟩,rfl⟩
    rintro ⟨b,⟨hb,e⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,e⟩
  rw [e]
  exact (S.compact B x y).image continuous_fst

end Series
end
end GS
