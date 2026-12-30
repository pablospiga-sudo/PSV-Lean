module

public import GS.Steps

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

namespace Data
variable (D : Data Γ A d)
include D

theorem elementary (x : V) (p : ℕ) (hi : 2*i+3 ≤ r) : Elementary p (Layer Γ A p r x i) :=
  ⟨D.cross (by omega) x p, fun _ m => D.exponent hi m⟩

variable [A.Normal] [FaithfulSMul G V] [Fact p.Prime]

theorem rank (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p) {h : ℕ}
    (ne : A.index ≠ 0) (le : A.index ≤ h) (x : V) (hi : 2*i+3 ≤ r) :
    i/2+1 ≤ (D.elementary x p hi).dim ∧
      (D.elementary x p hi).dim ≤ Nat.clog 2 (rateBase d h) * (i+1) := by
  let _ := D.layer_finite x (by omega : i ≤ r) p
  have E := D.elementary x p hi
  have hp := (Fact.out : p.Prime).one_lt
  constructor
  · apply (Nat.pow_le_pow_iff_right hp).mp
    rw [← E.size]
    exact D.rank_lower L pos P x hi
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Nat.pow_le_pow_left (show 2 ≤ p from hp) _).trans
  rw [← E.size,pow_mul]
  exact (D.layer_upper br L pos ne le x p (by omega : i ≤ r)).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem move_rank (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p)
    (hi : 2*i+3 ≤ r) {a : G} (e : Γ.Adj x y) (m : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    i ≤ (D.elementary x p hi).movementRank
      ((D.layer_norm (by omega : i ≤ r)).2 m.2.1) * rate d := by
  let _ := D.layer_finite x (by omega : i ≤ r) p
  apply (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
  rw [pow_mul,← Elementary.class_power]
  exact D.movement br L pos P hi e m ns

end Data
end GS
