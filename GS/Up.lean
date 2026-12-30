module

public import GS.Lift

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {d : Degrees} {V : Type u} {Γ : SimpleGraph V} {G : Type v} [Group G] [MulAction G V]
variable {A : Subgroup G} {π : Node d → V}

def lifts (G : Type v) [Group G] [MulAction G V] (π : Node d → V) :
    Subgroup (G × Equiv.Perm (Node d)) where
  carrier := {g | (∀ x, π (g.2 x) = g.1 • π x) ∧ PreservesPerm (tree d) g.2 ∧
    ∀ x, colour (g.2 x) = colour x}
  one_mem' := ⟨fun x => (one_smul _ _).symm,fun _ _ => Iff.rfl,fun _ => rfl⟩
  mul_mem' {g h} a b := by
    refine ⟨fun x => ?_,fun x y => (b.2.1 x y).trans (a.2.1 _ _),
      fun x => (a.2.2 _).trans (b.2.2 x)⟩
    change π (g.2 (h.2 x)) = (g.1*h.1) • π x
    rw [a.1,b.1,mul_smul]
  inv_mem' {g} a := by
    constructor
    · intro x
      change π (g.2.symm x) = g.1⁻¹ • π x
      rw [eq_inv_smul_iff,← a.1,Equiv.apply_symm_apply]
    refine ⟨?_,fun x => ?_⟩
    · intro x y
      change (tree d).Adj x y ↔ (tree d).Adj (g.2.symm x) (g.2.symm y)
      simpa only [Equiv.apply_symm_apply] using (a.2.1 (g.2.symm x) (g.2.symm y)).symm
    change colour (g.2.symm x) = colour x
    simpa only [Equiv.apply_symm_apply] using (a.2.2 (g.2.symm x)).symm

def down (G : Type v) [Group G] [MulAction G V] (π : Node d → V) : lifts G π →* G :=
  (MonoidHom.fst _ _).comp (lifts G π).subtype

instance liftAction : MulAction (lifts G π) (Node d) where
  smul g x := g.val.2 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma downstairs (g : lifts G π) (x : Node d) : π (g • x) = down G π g • π x := g.property.1 _

theorem up_act (G : Type v) [Group G] [MulAction G V] (π : Node d → V) :
    Preserves (tree d) (lifts G π) := fun g => g.property.2.1

abbrev upstairs (A : Subgroup G) (π : Node d → V) := A.comap (down G π)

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

lemma lift_to (p : Preserves Γ G) (a : G) {x y : Node d}
    (t : colour y = colour x) (h : π y = a • π x) :
    ∃ g : lifts G π, down G π g = a ∧ g • x = y := by
  obtain ⟨k,⟨u,m,r⟩,_⟩ := lift_perm C p a x y h
  have q : ∀ z, colour (k z) = colour z :=
    keeps_colour r (x := x) (by rw [u,t])
  exact ⟨⟨(a,k),m,r,q⟩,rfl,u⟩

omit C in
lemma down_index (G : Type v) [Group G] [MulAction G V] (A : Subgroup G)
    [A.FiniteIndex] (π : Node d → V) : (upstairs A π).index ≤ A.index := by
  rw [upstairs,index_comap]
  rw [← relIndex_top_right (H := A)]
  exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero)

lemma down_inj {x : Node d} {g h : lifts G π} (gx : g • x = x) (hx : h • x = x)
    (e : down G π g = down G π h) : g = h := by
  apply Subtype.ext
  apply Prod.ext e
  apply Equiv.ext
  exact congrFun (C.agrees (biregular_tree d).connected (f := fun z => g • z) (k := fun z => h • z)
    (fun _ _ b => (g.property.2.1 _ _).mp b) (fun _ _ b => (h.property.2.1 _ _).mp b)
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
    ⟨fun a b e => Subtype.ext (down_inj C (mem_stabilizer_iff.mp a.property)
      (mem_stabilizer_iff.mp b.property) (congrArg Subtype.val e)),
      fun a => by
        obtain ⟨g,t,h⟩ := lift_to C p a.val (x := x) (y := x) rfl (mem_stabilizer_iff.mp a.property).symm
        exact ⟨⟨g,mem_stabilizer_iff.mpr h⟩,Subtype.ext t⟩⟩

variable {j : ℕ}
lemma local_map (p : Preserves Γ G) (x : Node d) (l : Γ.neighborSet (π x) ≃ Fin j)
    (a : stabilizer (lifts G π) x) :
    starHom (up_act G π) x ((C.star x).trans l) a =
      starHom p (π x) l (stabilizerIso C p x a) := by
  apply Equiv.Perm.ext
  intro i
  obtain ⟨y,rfl⟩ := ((C.star x).trans l).surjective i
  rw [starHom_apply, Equiv.trans_apply,Equiv.trans_apply,starHom_apply]
  exact congrArg l (Subtype.ext (downstairs a.val y.val))

theorem local_images (p : Preserves Γ G) (A : Subgroup G) (x : Node d)
    (l : Γ.neighborSet (π x) ≃ Fin j) :
    let f := starHom (up_act G π) x ((C.star x).trans l)
    let k := starHom p (π x) l
    f.range = k.range ∧ ((upstairs A π).subgroupOf (stabilizer (lifts G π) x)).map f =
      (A.subgroupOf (stabilizer G (π x))).map k := by
  intro f k
  constructor
  · ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,(local_map C p x l b).symm⟩
    rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := (stabilizerIso C p x).surjective b
    exact ⟨_,local_map C p x l c⟩
  ext a
  constructor
  · rintro ⟨b,t,rfl⟩
    exact ⟨stabilizerIso C p x b,t,(local_map C p x l b).symm⟩
  rintro ⟨b,t,rfl⟩
  obtain ⟨c,rfl⟩ := (stabilizerIso C p x).surjective b
  exact ⟨c,t,local_map C p x l c⟩


/-- Restricting to the colour-preserving lifts loses no pointwise edge stabilisers. -/
noncomputable def edgeIso (C : Covers (tree d) Γ π) (p : Preserves Γ G)
    {x y : Node d} (e : (tree d).Adj x y) :
    ↥(stabilizer (lifts G π) x ⊓ stabilizer (lifts G π) y : Subgroup (lifts G π)) ≃*
    ↥(stabilizer G (π x) ⊓ stabilizer G (π y) : Subgroup G) :=
  MulEquiv.ofBijective
    ({ toFun := fun a => ⟨down G π a.val,down_fix a.property.1,down_fix a.property.2⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl } :
       ↥(stabilizer (lifts G π) x ⊓ stabilizer (lifts G π) y : Subgroup (lifts G π)) →*
       ↥(stabilizer G (π x) ⊓ stabilizer G (π y) : Subgroup G))
    ⟨fun a b h => Subtype.ext (down_inj C (mem_stabilizer_iff.mp a.property.1)
      (mem_stabilizer_iff.mp b.property.1) (congrArg Subtype.val h)), by
      intro a
      obtain ⟨g,t,h⟩ := lift_to C p a.val (x := x) (y := x) rfl
        (mem_stabilizer_iff.mp a.property.1).symm
      have hy : g • y = y := by
        have k := (up_act G π g x y).mp e
        rw [h] at k
        exact C.unique k e (by rw [downstairs g y,t,mem_stabilizer_iff.mp a.property.2])
      exact ⟨⟨g,mem_stabilizer_iff.mpr h,mem_stabilizer_iff.mpr hy⟩,Subtype.ext t⟩⟩

end GS
