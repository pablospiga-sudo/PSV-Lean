module
public import GS.Growth
public import PSV.Linear

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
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

variable [A.Normal]

lemma factor_eq (x y : V) (move : ∃ g : G, g • x = y) (p r i : ℕ) : factor Γ A p r x i = factor Γ A p r y i := by
  obtain ⟨g,rfl⟩ := move
  cases i with
  | zero => simp only [factor,Block,← D.layer_cj g p r _ x,card_cj]
  | succ j =>
    simp only [factor,← D.layer_cj g p r _ x]
    exact (relIndex_map_map_of_injective _ _ (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).symm

variable [FaithfulSMul G V]

theorem sum_bound (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r) {h : ℕ} (ne : A.index ≠ 0)
    (le : A.index ≤ h) (x : V) (p : ℕ) :
    ∏ k ∈ Finset.range (r+1), factor Γ A p r x k ≤ rateBase d h ^ (r+1) := by
  rw [factor_prod]
  exact D.layer_upper br L pos ne le x p le_rfl


/-- The rank calculation can be done by counting centraliser indices.
There is no identification of the different codomains of the operators. -/
theorem movement [Fact p.Prime] (br : Branch Γ) (L : Last Γ A r)
    (pos : 2 ≤ r) (P : EdgeP Γ A p)
    (hi : 2*i+3 ≤ r) {a : G} (e : Γ.Adj x y) (m : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    p^i ≤ (cl (Layer Γ A p r x i) a)^(rate d) := by
  let _ := D.layer_finite x (by omega : i ≤ r) p
  have n : 1 ≤ cl (Layer Γ A p r x i) a := Nat.pos_of_ne_zero ri_ne
  cases i with
  | zero =>
    rw [pow_zero]
    exact Nat.pow_pos n
  | succ j =>
    let _ := D.layer_finite y (by omega : j ≤ r) p
    have le : Layer Γ A p r y j ≤ stabilizer G y :=
      (D.layer_ball (by omega : j ≤ r)).trans ball_stab
    rw [rate,mul_comm 4,pow_mul]
    refine le_trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show j+1 ≤ (j/2+1)*4 by omega)) ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    apply (D.rank_lower L pos P y (by omega : 2*j+3 ≤ r)).trans
    apply D.list_bound br e m ns le n
    intro g t gx ty
    have l : Γ.Adj ((t*g) • x) y := by
      rw [mul_smul,gx]
      exact ty ▸ (D.act t _ _).mp e
    have u : Γ.dist ((t*g) • x) y + j ≤ j+1 := by rw [dist_eq_one_iff_adj.mpr l]; omega
    let _ := D.layer_finite ((t*g) • x) (by omega : j+1 ≤ r) p
    rw [← cl_cj (t*g) a, D.layer_cj]
    exact relIndex_le_of_le_right (D.layers_from u) ri_ne

end Data
end GS
