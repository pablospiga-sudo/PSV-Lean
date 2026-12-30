module

public import GS.Germs
public import Mathlib.Order.BooleanAlgebra.Basic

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
variable [T2Space G] [Clean G]

namespace Germ
variable {a b : Germ G}
lemma opposite (a b : Germ G) : a ≤ b.perp ↔ b ≤ a.perp := by
  rw [← orth,← orth,inf_comm]

lemma anti (h : a ≤ b) : b.perp ≤ a.perp := by
  apply (orth _ _).mp
  exact eq_bot_iff.mpr ((inf_le_inf_right _ h).trans_eq ((orth b _).mpr le_rfl))

lemma double (a : Germ G) : a ≤ a.perp.perp := (opposite _ _).mpr le_rfl

lemma triple (a : Germ G) : a.perp.perp.perp = a.perp :=
  le_antisymm (anti a.double) a.perp.double

lemma pbot : (⊥ : Germ G).perp = ⊤ := top_le_iff.mp ((opposite _ _).mpr bot_le)
lemma ptop : (⊤ : Germ G).perp = ⊥ := by
  have e := (orth (⊤ : Germ G) (⊤ : Germ G).perp).mpr le_rfl
  rwa [top_inf_eq] at e

theorem fixed_iff (a : Germ G) : a.perp.perp = a ↔ ∃ b : Germ G, b.perp = a :=
  ⟨fun h => ⟨_,h⟩,by rintro ⟨b,rfl⟩;exact b.triple⟩
end Germ

def LC (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Clean G] :=
  {a : Germ G // a.perp.perp = a}

namespace LC
variable {a b c : LC G}
instance : PartialOrder (LC G) := inferInstanceAs (PartialOrder {a : Germ G // a.perp.perp = a})

lemma ext (h : a.val = b.val) : a = b := Subtype.ext h
lemma val_le : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

instance : BoundedOrder (LC G) where
  top := ⟨⊤,by rw [Germ.ptop,Germ.pbot]⟩
  bot := ⟨⊥,by rw [Germ.pbot,Germ.ptop]⟩
  bot_le _ := show (⊥ : Germ G) ≤ _ from bot_le
  le_top _ := show _ ≤ (⊤ : Germ G) from le_top

instance : Compl (LC G) := ⟨fun x => ⟨x.val.perp,x.val.triple⟩⟩

lemma invol (a : LC G) : aᶜᶜ = a := ext a.property
lemma rev (h : a ≤ b) : bᶜ ≤ aᶜ := Germ.anti h

def inter (a b : LC G) : LC G :=
  ⟨a.val ⊓ b.val,le_antisymm (le_inf ((Germ.anti (Germ.anti inf_le_left)).trans_eq a.property)
    ((Germ.anti (Germ.anti inf_le_right)).trans_eq b.property)) (Germ.double _)⟩

instance : SemilatticeInf (LC G) where
  inf := inter
  inf_le_left a b := show a.val ⊓ b.val ≤ a.val from inf_le_left
  inf_le_right a b := show a.val ⊓ b.val ≤ b.val from inf_le_right
  le_inf _ _ _ l r := le_inf (val_le.mpr l) (val_le.mpr r)

lemma perp_le (a b : LC G) : a ≤ bᶜ ↔ b ≤ aᶜ := Germ.opposite _ _
lemma test (a b : LC G) : a ⊓ b = ⊥ ↔ b ≤ aᶜ := by
  refine ⟨fun e => (Germ.orth a.val b.val).mp ?_,fun h => ext ((Germ.orth a.val b.val).mpr h)⟩
  exact congrArg (fun x : LC G => x.val) e

lemma criterion (a b : LC G) : a ≤ b ↔ bᶜ ⊓ a = ⊥ := by rw [test,invol]

instance : Lattice (LC G) where
  sup a b := (aᶜ ⊓ bᶜ)ᶜ
  le_sup_left a _ := (perp_le a _).mpr inf_le_left
  le_sup_right _ b := (perp_le b _).mpr inf_le_right
  sup_le _ _ c l r := (rev (le_inf (rev l) (rev r))).trans_eq (invol c)

lemma join_c (a b : LC G) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := invol _

lemma distribute (a b c : LC G) : a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) := by
  rw [criterion,← inf_assoc,join_c,inf_comm, test]
  rw [join_c]
  refine le_inf ((test _ _).mp ?_) ((test _ _).mp ?_)
  · rw [inf_comm b,inf_assoc]
    exact (test _ _).mpr ((perp_le _ _).mpr inf_le_left)
  · rw [inf_comm c,inf_assoc]
    exact (test _ _).mpr ((perp_le _ _).mpr inf_le_right)

instance : DistribLattice (LC G) := DistribLattice.ofInfSupLe distribute

instance : BooleanAlgebra (LC G) where
  inf_compl_le_bot a := ((test _ _).mpr le_rfl).le
  top_le_sup_compl a := by
    rw [criterion,join_c,inf_top_eq]
    exact (test _ _).mpr le_rfl
  le_top _ := le_top
  bot_le _ := bot_le
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

end LC
end
end GS
