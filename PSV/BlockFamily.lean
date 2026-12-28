module

public import PSV.RestrictedAction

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

def others (I : Set (Subgroup P)) (R : Subgroup P) := sSup {B | B ∈ I ∧ B ≠ R}
abbrev holder (L R : Subgroup P) := L ⊓ normalizer (R : Set P)
abbrev pin (L R : Subgroup P) (y : Ω) := holder L R ⊓ stabilizer P y
abbrev arm (R : Subgroup P) (y : Ω) := R ⊓ stabilizer P y
abbrev part (L R : Subgroup P) (y : Ω) (C : Subgroup P) := C ⊔ pin L R y

structure Family (L D : Subgroup P) (I : Set (Subgroup P)) : Prop where
  rel : Relative L D
  two : I.Nontrivial
  inner : ∀ R ∈ I, R ≤ D
  moved : ∀ g ∈ L, ∀ R ∈ I, cj g R ∈ I
  orbit : ∀ R ∈ I, ∀ B ∈ I, ∃ g ∈ L, cj g R = B
  norm : ∀ R ∈ I, sSup I ≤ normalizer (R : Set P)
  all : Transitive (sSup I)
  omitOne : ∀ R ∈ I, ¬Transitive (others I R)

structure Eligible (L : Subgroup P) (I : Set (Subgroup P)) (R : Subgroup P) (y : Ω)
    (C : Subgroup P) : Prop where
  low : arm R y ≤ C
  high : C ≤ R
  norm : pin L R y ≤ normalizer (C : Set P)
  full : Transitive (others I R ⊔ C)

structure Selected (L : Subgroup P) (I : Set (Subgroup P)) (R : Subgroup P) (y : Ω)
    (C : Subgroup P) : Prop extends Eligible L I R y C where
  least : ∀ B ≤ C, Eligible L I R y B → C ≤ B

variable (F : Family L D I) (m : R ∈ I)
namespace Family
include F
lemma inside : sSup I ≤ L := (sSup_le F.inner).trans F.rel.1
include m
lemma fixed : sSup I ≤ holder L R := le_inf F.inside (F.norm _ m)

omit F m in
lemma other : others I R ≤ sSup I :=
  sSup_le fun _ h => le_sSup h.1

lemma not_full : ¬Transitive R := by
  obtain ⟨B,h,n⟩ := F.two.exists_ne R
  have b : R ≤ others I B := le_sSup (s:={Z | Z ∈ I ∧ Z ≠ B}) ⟨m,Ne.symm n⟩
  intro t
  apply F.omitOne _ h
  intro x y
  obtain ⟨g,l,w⟩ := t x y
  exact ⟨g,b l,w⟩

omit m
lemma rest_norm : holder L R ≤ normalizer (others I R : Set P) := by
  apply norm_family
  rintro a h B ⟨b,e⟩
  exact ⟨F.moved _ h.1 _ b,fun t => e (by rw [← cj_inv a B,t,cj_id (inv_mem h.2)])⟩

lemma initial : Eligible L I R y R := by
  have b : sSup I ≤ others I R ⊔ R := by
    intro g l
    exact (show sSup I ≤ others I R ⊔ R from sSup_le fun B b => by
      by_cases e : B = R
      · rw [e];exact le_sup_right
      exact (le_sSup (s:={Z | Z ∈ I ∧ Z ≠ R}) ⟨b,e⟩).trans le_sup_left) l
  refine ⟨inf_le_left,le_rfl,fun _ n => n.1.2,fun x z => ?_⟩
  obtain ⟨g,l,t⟩ := F.all x z
  exact ⟨g,b l,t⟩

lemma select [Finite Ω] (y : Ω) : ∃ C, Selected L I R y C := by
  let T := {Z | ∃ C, Eligible L I R y C ∧ sweep C y = Z}
  obtain ⟨_,⟨C,p,rfl⟩,minimal⟩ :=
    (Set.toFinite T).exists_minimal ⟨_,_,F.initial,rfl⟩
  exact ⟨C,p,fun B l b => sweep_le p.high b.low b.high (minimal ⟨B,b,rfl⟩ (sweep_mono l y))⟩
end Family
end Blocks
end
end PSV
