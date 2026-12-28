module

public import PSV.Growth

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

noncomputable def factor (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x : V) : ℕ → ℕ
  | 0 => Nat.card (Block Γ A p r x)
  | j+1 => (Layer Γ A p r x j).relIndex (Layer Γ A p r x (j+1))

namespace Data
variable (D : Data Γ A d)
include D

omit D in
lemma factor_prod (x : V) (p r i : ℕ) :
    ∏ k ∈ Finset.range (i+1), factor Γ A p r x k = Nat.card (Layer Γ A p r x i) := by
  induction i with
  | zero => simp [factor,Block]
  | succ i ih =>
    rw [Finset.prod_range_succ,ih,mul_comm]
    have e := relIndex_mul_card (Layer Γ A p r x i) (Layer Γ A p r x (i+1))
    rw [inf_eq_left.mpr (layer_mono (Nat.le_succ i))] at e
    exact e

variable [A.Normal] [IsPretransitive G V]

lemma factor_eq (x y : V) (p r i : ℕ) : factor Γ A p r x i = factor Γ A p r y i := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  cases i with
  | zero => exact D.layer_card _ _ _ _ _
  | succ j =>
    simp only [factor,← D.layer_cj g p r _ x]
    exact (relIndex_map_map_of_injective _ _ (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).symm

variable [FaithfulSMul G V]

theorem sum_bound (L : Last Γ A r) (pos : 1 ≤ r) {h : ℕ} (ne : A.index ≠ 0)
    (le : A.index ≤ h) (x : V) (p : ℕ) :
    ∏ k ∈ Finset.range (r+1), factor Γ A p r x k ≤ rateBase d h ^ (r+1) := by
  rw [factor_prod]
  exact D.layer_upper L pos ne le x p le_rfl

theorem movement [Fact p.Prime] (L : Last Γ A r) (pos : 1 ≤ r) (P : EdgeP Γ A p)
    (hi : 2*i+2 ≤ r) {a : G} (e : Γ.Adj x y) (m : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    p^i ≤ (cl (Layer Γ A p r x i) a)^(2*(d-1)) := by
  let _ := D.layer_finite x (by omega : i ≤ r) p
  have n : 1 ≤ cl (Layer Γ A p r x i) a := Nat.pos_of_ne_zero ri_ne
  cases i with
  | zero =>
    rw [pow_zero]
    exact Nat.pow_pos n
  | succ j =>
    let _ := D.layer_finite x (by omega : j ≤ r) p
    have le : Layer Γ A p r x j ≤ stabilizer G x ⊓ stabilizer G y :=
      fun _ h => (ball_arc e (ball_sub (by omega : 1 ≤ r-j)
        (D.layer_ball (by omega : j ≤ r) h))).2
    apply (D.rank_lower L pos P x (by omega : 2*j+2 ≤ r)).trans
    apply D.list_bound e m ns le n
    intro g hg
    have t : Γ.dist (g • x) x + j ≤ j+1 := by
      rcases hg with k|k <;> rw [k]
      · simp
      rw [dist_eq_one_iff_adj.mpr e.symm]; omega
    let _ := D.layer_finite (g • x) (by omega : j+1 ≤ r) p
    rw [← cl_cj g a, D.layer_cj]
    exact relIndex_le_of_le_right (D.layers_from t) ri_ne

end Data
end PSV
