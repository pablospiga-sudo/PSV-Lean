module

public import PSV.Local
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Perm

/-!
# The propositions to be proved

Preserves and starAction use the graph conventions of the earlier Weiss Lean
project. No primitive-action hypothesis or fixed-radius assumption is imported.
We label each star independently. Multiplication in Lean acts on the left.
-/
@[expose] public section

namespace PSV
open SimpleGraph MulAction
universe u v
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : ℕ}

def Preserves (Γ : SimpleGraph V) (G : Type v) [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) (x y : V), Γ.Adj x y ↔ Γ.Adj (g • x) (g • y)

@[instance_reducible] def starAction (p : Preserves Γ G) (x : V) :
    MulAction (stabilizer G x) (Γ.neighborSet x) where
  smul g y := ⟨g.val • y.val, by
    have h := (p g.val x y.val).mp y.property
    rw [mem_stabilizer_iff.mp g.property] at h
    exact h⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g.val h.val y.val)

/-- The map from the vertex stabilizer to permutations of the labelled star. -/
def starHom (p : Preserves Γ G) (x : V) (e : Γ.neighborSet x ≃ Fin d) :
    stabilizer G x →* Equiv.Perm (Fin d) :=
  letI := starAction p x
  e.permCongrHom.toMonoidHom.comp (toPermHom _ _)

theorem starHom_apply (p : Preserves Γ G) (x : V) (e : Γ.neighborSet x ≃ Fin d)
    (g : stabilizer G x) (y : Γ.neighborSet x) :
    starHom p x e g (e y) = e (⟨g.val • y.val, by
      have h := (p g.val x y.val).mp y.property
      rw [mem_stabilizer_iff.mp g.property] at h
      exact h⟩ : Γ.neighborSet x) := by
  let _ := starAction p x
  change e (g • (e.symm (e y))) = e (g • y)
  rw [e.symm_apply_apply]

/-- At every x the induced permutation group is L, up to relabelling.
Each bijection also asserts that the valency is d. -/
def Locally (p : Preserves Γ G) (L : Subgroup (Equiv.Perm (Fin d))) : Prop :=
  ∀ x : V, ∃ e : Γ.neighborSet x ≃ Fin d, (starHom p x e).range = L

/-- In a given labelling, the smaller group is the image of A ∩ Gₓ. -/
def LocalPair (p : Preserves Γ G) (A : Subgroup G) (d : ℕ) : Prop :=
  ∀ x : V, ∃ e : Γ.neighborSet x ≃ Fin d,
    Relative (starHom p x e).range ((A.subgroupOf (stabilizer G x)).map (starHom p x e))

theorem localPair_top {p : Preserves Γ G} {L : Subgroup (Equiv.Perm (Fin d))}
    (loc : Locally p L) (semi : Semiprimitive L) : LocalPair p ⊤ d := by
  intro x
  obtain ⟨e, he⟩ := loc x
  refine ⟨e, ?_⟩
  rw [Subgroup.top_subgroupOf, Subgroup.map_top, he, relative_self]
  exact semi

/-- Graph-restrictiveness for finite graphs. The bound is chosen before V and G. -/
def GraphRestrictive (L : Subgroup (Equiv.Perm (Fin d))) : Prop :=
  ∃ c : ℕ, ∀ (V : Type u) (G : Type v) [Finite V] [Group G] [MulAction G V]
    [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
    Γ.Connected → ∀ p : Preserves Γ G, Locally p L →
    ∀ x y, Γ.Adj x y → Nat.card ↥(stabilizer G x ⊓ stabilizer G y : Subgroup G) ≤ c

/-- Theorem 1.2. The graph may be infinite. Index zero is Lean's convention for
infinite index, so the finite-index condition must be stated separately. -/
def RelativeBound : Prop :=
  ∀ d h : ℕ, 0 < d → 0 < h → ∃ b : ℕ,
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
    Γ.Connected → (∀ x : V, Finite (stabilizer G x)) →
    ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex →
    A.index ≤ h → LocalPair p A d → ∀ x : V, Nat.card (stabilizer G x) ≤ b

/-- Sufficiency, the new direction of Theorem 1.1. -/
def Sufficiency : Prop :=
  ∀ d : ℕ, 0 < d → ∀ L : Subgroup (Equiv.Perm (Fin d)),
    Semiprimitive L → GraphRestrictive.{u,v} L

/-- The reverse direction is a separate proof obligation. -/
def Necessity : Prop :=
  ∀ d : ℕ, 0 < d → ∀ L : Subgroup (Equiv.Perm (Fin d)),
    Transitive L → GraphRestrictive.{u,v} L → Semiprimitive L

/-- Theorem 1.1 for nonempty finite transitive permutation groups. -/
def Conjecture : Prop :=
  ∀ d : ℕ, 0 < d → ∀ L : Subgroup (Equiv.Perm (Fin d)),
    Transitive L → (GraphRestrictive.{u,v} L ↔ Semiprimitive L)

/-- Conditional deduction using A = G. We keep the vertex bound itself
as the arc bound, since this suffices for existence. -/
theorem sufficiency_of_relative (r : RelativeBound.{u,v}) : Sufficiency.{u,v} := by
  intro d hd L semi
  obtain ⟨b, hb⟩ := r d 1 hd Nat.one_pos
  refine ⟨b, ?_⟩
  intro V G _ _ _ _ _ Γ hc p loc x y _
  let _ : Finite G := Finite.of_injective (toPermHom G V)
    (toPerm_injective (α := G) (β := V))
  have small := hb V G Γ hc (fun _ => inferInstance) p ⊤ inferInstance inferInstance
    (by rw [Subgroup.index_top]) (localPair_top loc semi) x
  exact (Subgroup.card_le_of_le inf_le_left).trans small

theorem conjecture_of_inputs (r : RelativeBound.{u,v}) (n : Necessity.{u,v}) :
    Conjecture.{u,v} := by
  intro d hd L t
  exact ⟨n d hd L t, sufficiency_of_relative r d hd L⟩

end PSV
