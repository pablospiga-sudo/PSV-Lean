module

public import PSV.StarLabelling

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]

/-- A finite locally L pair with an arc of order n, in independently
specified vertex and group universes. -/
def Witness (L : Subgroup (Equiv.Perm (Fin d))) (n : ℕ) : Prop :=
  ∃ (V : Type u) (G : Type v) (_ : Finite V) (_ : Finite G) (_ : Group G)
    (_ : MulAction G V) (_ : FaithfulSMul G V) (_ : IsPretransitive G V)
    (Γ : SimpleGraph V) (_ : Γ.Connected) (p : Preserves Γ G) (_ : Locally p L),
    (∀ x y z t, Γ.Adj x y → Γ.Adj z t → ∃ a : G, a • x = z ∧ a • y = t) ∧
    ∃ x y, Γ.Adj x y ∧ Nat.card ↥(stabilizer G x ⊓ stabilizer G y : Subgroup G) = n

namespace Realisation
variable {C : Subgroup X} {σ : C ≃* C} {G : Type} [Group G] (r : Realisation C σ G)

@[instance_reducible] def liftedAction :
    MulAction (ULift.{v} G) (ULift.{u} (G ⧸ r.e.range)) where
  smul g z := ULift.up (g.down • z.down)
  one_smul z := ULift.ext (one_smul G z.down)
  mul_smul g h z := ULift.ext (mul_smul g.down h.down z.down)

def liftedOrigin :
    letI : MulAction (ULift.{v} G) (ULift.{u} (G ⧸ r.e.range)) := r.liftedAction
    Origin r.up (ULift.{u} (G ⧸ r.e.range)) :=
  letI : MulAction (ULift.{v} G) (ULift.{u} (G ⧸ r.e.range)) := r.liftedAction
  { o := ULift.up ↑(1:G)
    moves := fun x => by
      obtain ⟨g,h⟩ := QuotientGroup.mk_surjective x.down
      refine ⟨ULift.up g,ULift.ext ?_⟩
      change (↑(g*1) : G ⧸ r.e.range) = x.down
      rw [mul_one,h]
    fix := fun g => by
      have u : g.down • (↑(1:G) : G ⧸ r.e.range) = ↑(1:G) ↔ g.down ∈ r.e.range := by
        rw [← mem_stabilizer_iff,stabilizer_quotient]
      constructor
      · intro t
        obtain ⟨a,h⟩ := u.mp (congrArg ULift.down t)
        exact ⟨a,ULift.ext h⟩
      rintro ⟨a,h⟩
      exact ULift.ext (u.mpr ⟨a,congrArg ULift.down h⟩) }

end Realisation

namespace Labelling
variable (P : Labelling X L) {σ : P.edge ≃* P.edge}

theorem witness_of_realisation {G : Type} [Group G] [Finite G] (r : Realisation P.edge σ G)
    (rig : Rigid P.edge σ) : Witness.{u,v} L (Nat.card P.edge) := by
  let V := ULift.{u} (G ⧸ r.e.range)
  let W := ULift.{v} G
  let _ : MulAction W V := r.liftedAction
  let O : Origin r.up V := r.liftedOrigin
  exact ⟨V,W,inferInstance,inferInstance,inferInstance,inferInstance,O.faithful rig,
    O.transitive,O.graph,O.connected,O.preserves,P.locally O,
    fun _ _ _ _ => O.arc_transitive,O.o,O.tip,O.base_arc,O.arc_order⟩

theorem witness [Finite X] (i : Function.Involutive σ) (rig : Rigid P.edge σ)
    (h : ∃ a, a ∉ P.edge) : Witness.{u,v} L (Nat.card P.edge) :=
  P.witness_of_realisation (Copies.realise P.edge σ i h) rig

end Labelling
end Converse
end
end PSV
