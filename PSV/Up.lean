module

public import PSV.Lift

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {d : ℕ} {V : Type u} {Γ : SimpleGraph V} {G : Type v} [Group G] [MulAction G V]
variable {A : Subgroup G} {π : Node d → V}

def lifts (G : Type v) [Group G] [MulAction G V] (π : Node d → V) :
    Subgroup (G × Equiv.Perm (Node d)) where
  carrier := {g | (∀ x, π (g.2 x) = g.1 • π x) ∧ PreservesPerm (tree d) g.2}
  one_mem' := ⟨fun x => (one_smul _ _).symm,fun _ _ => Iff.rfl⟩
  mul_mem' {g h} a b := by
    refine ⟨fun x => ?_,fun x y => (b.2 x y).trans (a.2 _ _)⟩
    change π (g.2 (h.2 x)) = (g.1*h.1) • π x
    rw [a.1,b.1,mul_smul]
  inv_mem' {g} a := by
    constructor
    · intro x
      change π (g.2.symm x) = g.1⁻¹ • π x
      rw [eq_inv_smul_iff,← a.1,Equiv.apply_symm_apply]
    intro x y
    change (tree d).Adj x y ↔ (tree d).Adj (g.2.symm x) (g.2.symm y)
    simpa only [Equiv.apply_symm_apply] using (a.2 (g.2.symm x) (g.2.symm y)).symm

def down (G : Type v) [Group G] [MulAction G V] (π : Node d → V) : lifts G π →* G :=
  (MonoidHom.fst _ _).comp (lifts G π).subtype

instance liftAction : MulAction (lifts G π) (Node d) where
  smul g x := g.val.2 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma downstairs (g : lifts G π) (x : Node d) : π (g • x) = down G π g • π x := g.property.1 _

theorem up_act (G : Type v) [Group G] [MulAction G V] (π : Node d → V) :
    Preserves (tree d) (lifts G π) := fun g => g.property.2

abbrev upstairs (A : Subgroup G) (π : Node d → V) := A.comap (down G π)

namespace Covers
variable (C : Covers (tree d) Γ π)
include C

lemma faith [FaithfulSMul G V] (c : Γ.Connected) :
    FaithfulSMul (lifts G π) (Node d) := by
  constructor
  intro g h e
  apply Subtype.ext
  apply Prod.ext
  · apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
    intro v
    obtain ⟨x,rfl⟩ := C.onto c (root d) v
    exact (downstairs g x).symm.trans ((congrArg π (e x)).trans (downstairs h x))
  exact Equiv.ext e

lemma lift_to (p : Preserves Γ G) (a : G) {x y : Node d} (h : π y = a • π x) :
    ∃ g : lifts G π, down G π g = a ∧ g • x = y := by
  obtain ⟨k,⟨t,m⟩,_⟩ := C.lift_perm p a x y h
  exact ⟨⟨(a,k),m⟩,rfl,t⟩

lemma transitive [IsPretransitive G V] (p : Preserves Γ G) :
    IsPretransitive (lifts G π) (Node d) := by
  constructor
  intro x y
  obtain ⟨a,t⟩ := exists_smul_eq G (π x) (π y)
  obtain ⟨g,_,h⟩ := C.lift_to p a t.symm
  exact ⟨g,h⟩

lemma down_onto (p : Preserves Γ G) (c : Γ.Connected) : Function.Surjective (down G π) := by
  intro a
  obtain ⟨y,h⟩ := C.onto c (root d) (a • π (root d))
  obtain ⟨g,k,_⟩ := C.lift_to p a h
  exact ⟨g,k⟩

lemma down_index (p : Preserves Γ G) (c : Γ.Connected) (A : Subgroup G) :
    (upstairs A π).index = A.index := index_comap_of_surjective A (C.down_onto p c)

lemma down_inj {x : Node d} {g h : lifts G π} (gx : g • x = x) (hx : h • x = x)
    (e : down G π g = down G π h) : g = h := by
  apply Subtype.ext
  apply Prod.ext e
  apply Equiv.ext
  exact congrFun (C.agrees (regular_tree d).connected (f := fun z => g • z) (k := fun z => h • z)
    (fun _ _ b => (g.property.2 _ _).mp b) (fun _ _ b => (h.property.2 _ _).mp b)
    (by intro a; rw [downstairs g a,e,downstairs h a]) (gx.trans hx.symm))

omit C in
lemma down_fix {x : Node d} {g : lifts G π} (m : g ∈ stabilizer (lifts G π) x) :
    down G π g ∈ stabilizer G (π x) :=
  mem_stabilizer_iff.mpr ((downstairs g x).symm.trans (congrArg π (mem_stabilizer_iff.mp m)))

noncomputable def stabilizerIso (C : Covers (tree d) Γ π) (p : Preserves Γ G) (x : Node d) :
    stabilizer (lifts G π) x ≃* stabilizer G (π x) :=
  MulEquiv.ofBijective
    ({ toFun := fun a => ⟨down G π a.val,down_fix a.property⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl } : stabilizer (lifts G π) x →* stabilizer G (π x))
    ⟨fun a b e => Subtype.ext (C.down_inj (mem_stabilizer_iff.mp a.property)
      (mem_stabilizer_iff.mp b.property) (congrArg Subtype.val e)),
      fun a => by
        obtain ⟨g,t,h⟩ := C.lift_to p a.val (mem_stabilizer_iff.mp a.property).symm
        exact ⟨⟨g,mem_stabilizer_iff.mpr h⟩,Subtype.ext t⟩⟩

lemma local_map (p : Preserves Γ G) (x : Node d) (l : Γ.neighborSet (π x) ≃ Fin d)
    (a : stabilizer (lifts G π) x) :
    starHom (up_act G π) x ((C.star x).trans l) a =
      starHom p (π x) l (C.stabilizerIso p x a) := by
  apply Equiv.Perm.ext
  intro i
  obtain ⟨y,rfl⟩ := ((C.star x).trans l).surjective i
  rw [starHom_apply, Equiv.trans_apply,Equiv.trans_apply,starHom_apply]
  exact congrArg l (Subtype.ext (downstairs a.val y.val))

theorem local_images (p : Preserves Γ G) (A : Subgroup G) (x : Node d)
    (l : Γ.neighborSet (π x) ≃ Fin d) :
    let f := starHom (up_act G π) x ((C.star x).trans l)
    let k := starHom p (π x) l
    f.range = k.range ∧ ((upstairs A π).subgroupOf (stabilizer (lifts G π) x)).map f =
      (A.subgroupOf (stabilizer G (π x))).map k := by
  intro f k
  constructor
  · ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,(C.local_map p x l b).symm⟩
    rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := (C.stabilizerIso p x).surjective b
    exact ⟨_,C.local_map p x l c⟩
  ext a
  constructor
  · rintro ⟨b,t,rfl⟩
    exact ⟨C.stabilizerIso p x b,t,(C.local_map p x l b).symm⟩
  rintro ⟨b,t,rfl⟩
  obtain ⟨c,rfl⟩ := (C.stabilizerIso p x).surjective b
  exact ⟨c,t,C.local_map p x l c⟩

theorem data (D : Data Γ A d) : Data (tree d) (upstairs A π) d := by
  refine ⟨(regular_tree d).connected,up_act G π,?_,?_⟩
  · intro x
    obtain ⟨l,h⟩ := D.pair (π x)
    have m := C.local_images D.act A x l
    exact ⟨(C.star x).trans l,by rw [m.1,m.2]; exact h⟩
  intro x
  let _ := D.fin (π x)
  exact Finite.of_equiv _ (C.stabilizerIso D.act x).symm.toEquiv

end Covers
end PSV
