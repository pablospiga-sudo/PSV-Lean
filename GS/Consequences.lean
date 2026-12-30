module
public import GS.Orbit
public import GS.Reduction

/-! Theorem 1.4 and its primitive special case, conditional on the relative
tree bound. We need only the hypotheses at the two ends of the chosen edge. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z


def Estimates {V : Type u} (G : Type v) [Group G] [MulAction G V] (x y : V)
    (a b c : ℕ) : Prop :=
  Nat.card (edge G x y) ≤ c ∧ Nat.card (stabilizer G x) ≤ a*c ∧
  Nat.card (stabilizer G y) ≤ b*c ∧ Nat.card (stabilizer G ({x,y} : Set V)) ≤ 2*c

def SemiprimitiveBound : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ c : ℕ, 0 < c ∧
  ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
    (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
    ∀ (p : Preserves Γ G) (x y : V), Γ.Adj x y →
    ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
    Semiprimitive (starHom p x i).range → Semiprimitive (starHom p y j).range →
    Estimates G x y a b c

def GoldschmidtSims : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ c : ℕ, 0 < c ∧
  ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
    (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
    ∀ (p : Preserves Γ G) (x y : V), Γ.Adj x y →
    ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
    IsPreprimitive (starHom p x i).range (Fin a) →
    IsPreprimitive (starHom p y j).range (Fin b) → Estimates G x y a b c

theorem semiprimitive_of_tree (r : TreeBound.{v}) : SemiprimitiveBound.{u,v} := by
  intro a b ha hb
  have pos : ∀ i, 0 < degrees a b i := by
    rintro (_|_)
    · exact ha
    exact hb
  obtain ⟨c,k⟩ := graph_of_tree.{u,v} (r _ pos 1 Nat.one_pos)
  refine ⟨c+1,Nat.succ_pos _,?_⟩
  intro V G _ _ _ Γ conn f p x y e i j s t
  have X : At p ⊤ x a := at_top.mpr ⟨i,s⟩
  have Y : At p ⊤ y b := at_top.mpr ⟨j,t⟩
  have z := Nat.le_succ_of_le (k V G Γ conn f p ⊤ inferInstance inferInstance
    (by rw [index_top]) x y e X Y)
  refine ⟨z,?_,?_,(setwise G e.ne).trans (Nat.mul_le_mul_left 2 z)⟩
  · rw [X.order e]
    exact Nat.mul_le_mul_left _ z
  rw [Y.order e.symm,show edge G y x = edge G x y from inf_comm _ _]
  exact Nat.mul_le_mul_left _ z

theorem primitive_of_semiprimitive (r : SemiprimitiveBound.{u,v}) : GoldschmidtSims.{u,v} := by
  intro a b ha hb
  obtain ⟨c,hc,k⟩ := r a b ha hb
  refine ⟨c,hc,?_⟩
  intro V G _ _ _ Γ conn f p x y e i j s t
  exact k V G Γ conn f p x y e i j
    (PSV.Paper.quasi_semi inferInstance) (PSV.Paper.quasi_semi inferInstance)

end GS
