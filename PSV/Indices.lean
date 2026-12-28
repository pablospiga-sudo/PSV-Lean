module

public import Mathlib.GroupTheory.Index

/-!
# Index inequalities in Sections 6.4 and 11.2

In Lean, H.relIndex K denotes [K : K ∩ H] and has value zero at infinite index.
The nonzero conclusions are essential parts of these two proofs.
-/
@[expose] public section

namespace PSV
open Subgroup
universe u
variable {G : Type u} [Group G]

/-- Equation (6.4). In the ambient group take J = Eₑ, T = Eₓᵧ,
X = Eₓ, Y = Eᵧ, U = Wₓ and V = Wᵧ. -/
theorem edge_index {J T X Y U V : Subgroup G} {m : ℕ}
    (double : T.relIndex J = 2) (tj : T ≤ J) (tx : T ≤ X) (ty : T ≤ Y)
    (common : U ⊓ V ≤ T) (pos : 0 < m)
    (left : U.relIndex X = m) (right : V.relIndex Y = m) :
    0 < (U ⊓ V).relIndex J ∧ (U ⊓ V).relIndex J ≤ 2 * m ^ 2 := by
  have lu : U.relIndex X ≠ 0 := left.symm ▸ pos.ne'
  have rv : V.relIndex Y ≠ 0 := right.symm ▸ pos.ne'
  have l : U.relIndex T ≠ 0 := fun h => lu (relIndex_eq_zero_of_le_right tx h)
  have r : V.relIndex T ≠ 0 := fun h => rv (relIndex_eq_zero_of_le_right ty h)
  have a : U.relIndex T ≤ m := (relIndex_le_of_le_right tx lu).trans_eq left
  have b : V.relIndex T ≤ m := (relIndex_le_of_le_right ty rv).trans_eq right
  rw [← relIndex_mul_relIndex _ _ _ common tj, double, Nat.mul_comm _ 2, pow_two]
  exact ⟨Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (relIndex_inf_ne_zero l r)),
    Nat.mul_le_mul_left 2 (relIndex_inf_le.trans (Nat.mul_le_mul a b))⟩

/-- Section 11.2. The loss comparison is cross-multiplied to stay in ℕ.
The ambient group plays the role of K. No finite index of R is assumed. -/
theorem loss_comparison (R : Subgroup G) {D F : Subgroup G} (df : D ≤ F)
    (finiteD : D.index ≠ 0) :
    0 < D.relIndex R ∧ 0 < F.relIndex R ∧ F.relIndex R ≤ F.index ∧
    F.index * D.relIndex R ≤ D.index * F.relIndex R := by
  have hD : D.relIndex ⊤ ≠ 0 := by rwa [relIndex_top_right]
  have hF : F.relIndex ⊤ ≠ 0 := fun h => hD (relIndex_eq_zero_of_le_left df h)
  have hDF : D.relIndex F ≠ 0 := fun h => hD (relIndex_eq_zero_of_le_right le_top h)
  have finite_restriction (A : Subgroup G) (ha : A.relIndex ⊤ ≠ 0) :
      0 < A.relIndex R :=
    Nat.pos_of_ne_zero (fun h => ha (relIndex_eq_zero_of_le_right le_top h))
  refine ⟨finite_restriction D hD, finite_restriction F hF, ?_, ?_⟩
  · rw [← relIndex_top_right F]
    exact relIndex_le_of_le_right le_top hF
  · have step : D.relIndex (F ⊓ R) ≤ D.relIndex F :=
      relIndex_le_of_le_right inf_le_left hDF
    have chain := relIndex_inf_mul_relIndex D F R
    rw [inf_of_le_left df] at chain
    rw [← chain, ← relIndex_mul_index df, ← Nat.mul_assoc, Nat.mul_comm F.index]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)

end PSV
