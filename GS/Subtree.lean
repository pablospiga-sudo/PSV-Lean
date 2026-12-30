module
public import GS.Transfer

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {d : Degrees} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X Y : Subgroup G} {x y z : Node d} {g b : G}

lemma Route.inside (r : Route X Y x y g) : g ∈ X ⊔ Y := by
  induction r with
  | start h => exact mem_sup_left h
  | left _ m _ ih => exact mul_mem ih (mem_sup_left m)
  | right _ m _ ih => exact mul_mem ih (mem_sup_right m)

namespace Joined
variable (F : Joined X Y x y)
include F

lemma keeps (h : g ∈ X ⊔ Y) (w : Node d) : colour (g • w) = colour w := by
  rw [sup_eq_closure] at h
  induction h using Subgroup.closure_induction generalizing w with
  | mem g h =>
    let k : Equiv.Perm (Node d) := MulAction.toPerm g
    have u : PreservesPerm (tree d) k := F.act g
    rcases h with m|m
    · exact keeps_colour u (x := x) (by change colour (g • x) = _;rw [mem_stabilizer_iff.mp (F.fix m)]) w
    exact keeps_colour u (x := y) (by change colour (g • y) = _;rw [mem_stabilizer_iff.mp (F.other m)]) w
  | one => rw [one_smul]
  | mul _ _ _ _ a b => rw [mul_smul,a,b]
  | inv g _ a => simpa using (a (g⁻¹ • w)).symm

lemma across_star (r : Route X Y x y g) (f : (tree d).Adj x (g • y)) : g • y ∈ sweep X y := by
  induction r with
  | start h => exact ⟨_,h,rfl⟩
  | @left g b h m t _ =>
    rw [dist_eq_one_iff_adj.mpr f] at t
    have k := F.vertex h.inside ((biregular_tree d).connected.dist_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t))).symm
    exact ⟨_,mul_mem k m,rfl⟩
  | right _ m _ ih =>
    rw [mul_smul,mem_stabilizer_iff.mp (F.other m)] at f ⊢
    exact ih f

lemma star : (tree d).neighborSet x ∩ patch X Y x y = sweep X y := by
  ext w
  constructor
  · rintro ⟨e,⟨g,h,rfl⟩|⟨g,h,rfl⟩⟩
    · have a := (F.keeps h x).symm.trans (flip (show (tree d).Adj x (g • x) from e))
      simp at a
    exact F.across_star (F.route h) e
  rintro ⟨b,h,rfl⟩
  have j := (F.act b _ _).mp F.edge
  rw [mem_stabilizer_iff.mp (F.fix h)] at j
  exact ⟨j,.inr ⟨b,mem_sup_left h,rfl⟩⟩

end Joined

/-- A fixed domain for the two local computations. -/
structure Domain (d : Degrees) (G : Type v) [Group G] [MulAction G (Node d)] where
  E : Subgroup G
  M : Set (Node d)
  stable : ∀ {g}, g ∈ E → ∀ {z}, z ∈ M → g • z ∈ M

namespace Domain
def ofEdge (X Y : Subgroup G) (x y : Node d) : Domain d G where
  E := X ⊔ Y
  M := patch X Y x y
  stable := by intro g h z t; exact Or.imp (sweep_go h) (sweep_go h) t

variable (U : Domain d G)
def perm : U.E →* Equiv.Perm U.M where
  toFun g :=
    { toFun := fun z => ⟨g.val • z.val,U.stable g.property z.property⟩
      invFun := fun z => ⟨g.val⁻¹ • z.val,U.stable (inv_mem g.property) z.property⟩
      left_inv := fun _ => Subtype.ext (inv_smul_smul _ _)
      right_inv := fun _ => Subtype.ext (smul_inv_smul _ _) }
  map_one' := Equiv.ext fun _ => Subtype.ext (one_smul G _)
  map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _)

abbrev Image := ULift.{v} U.perm.range
def send : U.E →* U.Image := MulEquiv.ulift.symm.toMonoidHom.comp U.perm.rangeRestrict
lemma onto : Function.Surjective U.send :=
  MulEquiv.ulift.symm.surjective.comp U.perm.rangeRestrict_surjective

@[instance_reducible] def onTree : MulAction U.Image U.M where
  smul g z := g.down.val z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
attribute [local instance] onTree
lemma sent (g : U.E) (z : U.M) : (U.send g • z).val = g.val • z.val := rfl
lemma faithful : FaithfulSMul U.Image U.M :=
  by constructor;intro g k h;exact ULift.ext (Subtype.ext (Equiv.ext h))
def graph : SimpleGraph U.M := (tree d).comap Subtype.val
lemma preserves (p : Preserves (tree d) G) : Preserves U.graph U.Image := by
  intro k z w
  obtain ⟨g,rfl⟩ := U.onto k
  exact p g.val z.val w.val

lemma connected (F : Joined X Y x y) (s : U.M = patch X Y x y) : U.graph.Connected := by
  let a : U.M := ⟨x,s.ge (.inl (sweep_self _ _))⟩
  let _ : Nonempty U.M := ⟨a⟩
  let v (k : G) (m : k ∈ X ⊔ Y) : U.M := ⟨k • x,s.ge (.inl ⟨_,m,rfl⟩)⟩
  let w (k : G) (m : k ∈ X ⊔ Y) : U.M := ⟨k • y,s.ge (.inr ⟨_,m,rfl⟩)⟩
  have e (k) (m) : U.graph.Adj (v k m) (w k m) := (F.act k _ _).mp F.edge
  have aux {g} (p : Route X Y x y g) :
      U.graph.Reachable a (v g p.inside) ∧ U.graph.Reachable a (w g p.inside) := by
    induction p with
    | @start g m =>
      have r : U.graph.Reachable a (v g (mem_sup_left m)) :=
        (show a = v g (mem_sup_left m) from Subtype.ext (mem_stabilizer_iff.mp (F.fix m)).symm) ▸
          (show U.graph.Reachable a a from .refl _)
      exact ⟨r,r.trans (e g (mem_sup_left m)).reachable⟩
    | @left g u h m _ ih =>
      have t : v (g*u) (mul_mem h.inside (mem_sup_left m)) = v g h.inside :=
        Subtype.ext ((mul_smul _ _ _).trans (by rw [mem_stabilizer_iff.mp (F.fix m)]))
      have r := t.symm ▸ ih.1
      exact ⟨r,r.trans (e _ (mul_mem h.inside (mem_sup_left m))).reachable⟩
    | @right g u h m _ ih =>
      have t : w (g*u) (mul_mem h.inside (mem_sup_right m)) = w g h.inside :=
        Subtype.ext ((mul_smul _ _ _).trans (by rw [mem_stabilizer_iff.mp (F.other m)]))
      have r := t.symm ▸ ih.2
      exact ⟨r.trans (e _ (mul_mem h.inside (mem_sup_right m))).symm.reachable,r⟩
  have all (z : U.M) : U.graph.Reachable a z := by
    rcases s.le z.property with ⟨k,m,u⟩ | ⟨k,m,u⟩
    · exact (show v k m = z from Subtype.ext u) ▸ (aux (F.route m)).1
    exact (show w k m = z from Subtype.ext u) ▸ (aux (F.route m)).2
  exact ⟨fun z w => (all z).symm.trans (all w)⟩
end Domain
end
end GS
