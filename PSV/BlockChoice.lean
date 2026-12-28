module

public import PSV.RestrictedBlock

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Blocks
variable {Ω : Type u}
local notation "P" => Equiv.Perm Ω
variable {L D R C B : Subgroup (Equiv.Perm Ω)} {I : Set (Subgroup (Equiv.Perm Ω))}
variable {x y z : Ω} {g : Equiv.Perm Ω}

def Properties (L : Subgroup P) (I : Set (Subgroup P)) (R : Subgroup P) (y : Ω) (Y : Set Ω) :=
  let U := R ⊓ stabilizer P Y
  let X := holder L R ⊓ stabilizer P Y
  1 < Y.ncard ∧ Y.ncard < Nat.card Ω ∧ sweep U y = Y ∧ Transitive (U ⊔ others I R) ∧
  (∀ a ∈ R, (∀ z ∈ Y, a • z = z) → a = 1) ∧
  ∀ (j : ℕ) (e : Y ≃ Fin j), Relative (restricted (fun i => (e.symm i).val) X)
    (restricted (fun i => (e.symm i).val) U)

lemma Selected.properties [Finite Ω] (F : Family L D I) (m : R ∈ I) (p : Selected L I R y C) :
    Properties L I R y (sweep C y) := by
  unfold Properties
  dsimp only
  rw [p.identifies F m,p.setwise F m]
  refine ⟨(p.proper F m).1,(p.proper F m).2,rfl,by rw [sup_comm];exact p.full,?_,?_⟩
  · intro a t h
    apply p.faithful F m t
    rwa [p.same]
  intro j e
  have v : Set.range (fun i => (e.symm i).val) = sweep (part L R y C) y := by
    rw [p.same]
    exact Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩;exact (e.symm i).property)
      (fun z hz => ⟨e ⟨z,hz⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩)
  exact (p.relative F m).image (Subtype.val_injective.comp e.symm.injective) v
    (represented e (by rw [← p.same];exact sweep_stab _ _)) (represented e (sweep_stab _ _))

/-- The partition at an index is specified by its part through each point.
The indices are the distinct subgroups themselves. -/
theorem choice_of_block [Finite Ω] (F : Family L D I) :
    ∃ Y : I → Ω → Set Ω,
      (∀ R y, y ∈ Y R y) ∧
      (∀ R y z, z ∈ Y R y → Y R z = Y R y) ∧
      (∀ (R B : I) (a : P), a ∈ L → cj a R.val = B.val → ∀ y, a • Y R y = Y B (a • y)) ∧
      ∀ R y, Properties L I R.val y (Y R y) := by
  have ne : Nonempty Ω := by
    obtain ⟨R,m,_,_,_⟩ := F.two
    by_contra e
    exact F.omitOne _ m fun x => (e ⟨x⟩).elim
  obtain ⟨U,u,p⟩ := F.equivariant
  have equiv (R B : I) (a : P) (h : a ∈ L) (t : cj a R.val = B.val) (y : Ω) :
      a • sweep (U R y) y = sweep (U B (a • y)) (a • y) := by
    rw [sweep_perm,u R B a h t]
  refine ⟨fun R y => sweep (U R y) y,fun _ _ => sweep_self _ _,?_,equiv,
    fun R y => (p R y).properties F R.property⟩
  rintro R y _ ⟨a,h,rfl⟩
  have k := F.fixed R.property (le_sSup R.property ((p R y).high h))
  exact (equiv R R a k.1 (cj_id k.2) y).symm.trans (mem_stabilizer_iff.mp (sweep_stab _ _ h))
end Blocks
end
end PSV
