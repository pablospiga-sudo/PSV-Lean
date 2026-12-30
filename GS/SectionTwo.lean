module
public import GS.Series
public import PSV.SectionTwo

/-! Common constants in the depth and order estimates of Section 2. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}


def constant (d h : ℕ) :=
  Nat.clog 2 (rateBase d h) + (Nat.clog 2 d + (Nat.clog 2 d * 2 + 1) * cost d)

lemma binary_cost (d h m : ℕ) :
    d * (d^2*m)^cost d ≤ 2^(constant d h * (1 + Nat.log 2 m)) := by
  have l := Nat.le_pow_clog (by decide : 1 < 2) d
  have k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  apply (Nat.mul_le_mul l (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left l 2) k) _)).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold constant
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  rw [add_mul (Nat.clog 2 d),mul_right_comm _ (cost d)]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
  apply Nat.mul_le_mul_right
  rw [mul_add,mul_one,add_mul,one_mul]
  omega

namespace Data
variable (D : Data Γ A d) [A.Normal] [FaithfulSMul G V] {h : ℕ}
include D

theorem lemma_2_2 (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) :
    (∀ j ≤ r, Nat.card (ballKernel Γ A x j) ≤ 2^(constant d h * (r+1-j))) ∧
    ∀ m : ℕ, 1 ≤ m →
      let T := Subgroup.closure {a : G | a ∈ ballKernel Γ A x 1 ∧ cl (stabilizer G x) a ≤ m}
      T ≤ ballKernel Γ A x (r - constant d h * (1 + Nat.log 2 m)) ∧
        Nat.card T ≤ 2^(constant d h * (1 + Nat.log 2 m)) := by
  constructor
  · intro j hj
    rw [pow_mul]
    exact (D.geometric br L pos ne le x hj).trans (Nat.pow_le_pow_left
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
  intro m hm T
  obtain ⟨deep,size⟩ := D.small_classes br L x hm
  obtain ⟨y,e⟩ := D.near L x
  have a := binary_cost d h m
  have t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.mul_pos (D.dpos e) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (D.dpos e)) hm))))).trans a)
  exact ⟨deep.trans (ball_sub (by omega)),size.trans a⟩


end Data
end GS
