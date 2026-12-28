module

public import PSV.TwoCopies
public import Mathlib.Algebra.Group.ULift

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]
variable (C : Subgroup X) (σ : C ≃* C)
open scoped Classical

structure Realisation (G : Type v) [Group G] where
  e : X →* G
  inj : Function.Injective e
  s : G
  sq : s*s = 1
  out : s ∉ e.range
  act : ∀ a : C, s*e a.val*s = e (σ a).val
  back : ∀ a : X, s*e a*s ∈ e.range → a ∈ C
  gen : ∀ R : Subgroup G, (∀ a, e a ∈ R) → s ∈ R → ∀ g, g ∈ R

namespace Copies
variable (i : Function.Involutive σ)

def generated := closure (Set.range reg ∪ {b C σ i})

def embedding : X →* generated C σ i :=
  reg.codRestrict _ (fun a => subset_closure (Or.inl ⟨a,rfl⟩))

def reversal : generated C σ i := ⟨b C σ i,subset_closure (Or.inr rfl)⟩

def realise (h : ∃ a : X, a ∉ C) : Realisation C σ (generated C σ i) where
  e := embedding C σ i
  inj := fun _ _ e => reg_injective (congrArg Subtype.val e)
  s := reversal C σ i
  sq := Subtype.ext (b_sq C σ i)
  out := fun ⟨a,t⟩ => outside C σ i h ⟨a,congrArg Subtype.val t⟩
  act a := Subtype.ext (b_conj C σ i a)
  back a := fun ⟨k,t⟩ => back C σ i a ⟨k,congrArg Subtype.val t⟩
  gen R m u g := by
    have l : generated C σ i ≤ R.map (generated C σ i).subtype := by
      apply (closure_le _).mpr
      rintro y (⟨a,rfl⟩|rfl)
      · exact mem_map.mpr ⟨_,m a,rfl⟩
      exact mem_map.mpr ⟨_,u,rfl⟩
    obtain ⟨k,n,t⟩ := mem_map.mp (l g.property)
    exact (Subtype.ext t : k = g) ▸ n

end Copies

namespace Realisation
variable {C σ}
variable {G : Type} [Group G] (r : Realisation C σ G)

def up : Realisation C σ (ULift.{v} G) where
  e := ⟨⟨fun a => ULift.up (r.e a),ULift.ext (map_one r.e)⟩,fun a b => ULift.ext (map_mul r.e a b)⟩
  inj := fun _ _ e => r.inj (congrArg ULift.down e)
  s := ULift.up r.s
  sq := ULift.ext r.sq
  out := fun ⟨a,e⟩ => r.out ⟨a,congrArg ULift.down e⟩
  act a := ULift.ext (r.act a)
  back a := fun ⟨k,e⟩ => r.back a ⟨k,congrArg ULift.down e⟩
  gen R m u g := by
    let j : G →* ULift.{v} G := ⟨⟨ULift.up,rfl⟩,fun _ _ => rfl⟩
    exact r.gen (R.comap j) m u g.down

end Realisation
end Converse
end
end PSV
