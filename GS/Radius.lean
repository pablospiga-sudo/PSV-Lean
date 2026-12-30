module
public import GS.Depth
public import PSV.Radius

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

namespace Data
variable (D : Data Γ A d) {h : ℕ}
include D

lemma at_zero (x : V) (ne : A.index ≠ 0) :
    (ballKernel Γ A x 0).relIndex (stabilizer G x) ≤ A.index := by
  rw [D.zero_ball,inf_relIndex_right]
  exact (relIndex_le_of_le_right (le_top : stabilizer G x ≤ ⊤)
    (by rwa [relIndex_top_right])).trans (relIndex_top_right A).le

lemma order_zero (x : V) (ne : A.index ≠ 0) (le : A.index ≤ h) :
    Nat.card (stabilizer G x) ≤ h * Nat.card (ballKernel Γ A x 0) := by
  apply restrict_bound (ballKernel Γ A x 0) ((D.at_zero x ne).trans le)
  rw [inf_eq_left.mpr ball_stab]

theorem fixed_radius (ne : A.index ≠ 0) (le : A.index ≤ h) (x : V) (i : ℕ) :
    (ballKernel Γ A x i).relIndex (stabilizer G x) ≤ radiusBound d h i := by
  classical
  induction i generalizing x with
  | zero => exact (D.at_zero x ne).trans le
  | succ i ih =>
    let _ := D.fin x
    obtain ⟨m,md,⟨l⟩⟩ := D.label x
    let F (k : Fin m) := ballKernel Γ A (l.symm k).val i
    have contain : ballKernel Γ A x i ⊓ (⨅ k, F k) ≤ ballKernel Γ A x (i+1) := by
      intro g hg
      refine in_ball.mpr ⟨hg.1.1,fun v hv => ?_⟩
      by_cases eq : v = x
      · subst v; exact mem_stabilizer_iff.mp (ball_stab hg.1)
      obtain ⟨y,e,t⟩ := D.pre eq
      rw [show Γ.dist v x = Γ.dist x v from dist_comm, show Γ.dist v y = Γ.dist y v from dist_comm] at t
      have hy : g ∈ ballKernel Γ A y i := by
        have b := iInf_le F (l ⟨y,e⟩) hg.2
        simpa [F] using b
      exact (in_ball.mp hy).2 v (by omega)
    apply (relIndex_le_of_le_left contain ri_ne).trans
    apply relIndex_inf_le.trans
    apply Nat.mul_le_mul (ih x)
    apply (relIndex_iInf_le F).trans
    have b : ∀ k, (F k).relIndex (stabilizer G x) ≤ d * radiusBound d h i := by
      intro k
      let _ := D.fin (l.symm k).val
      exact (triangle _ (stabilizer G (l.symm k).val) _).trans
        (Nat.mul_le_mul (D.subdegree (l.symm k).property) (ih _))
    have h₁ : ∏ k, (F k).relIndex (stabilizer G x) ≤ (d * radiusBound d h i)^m := by
      simpa using (Finset.prod_le_prod (s := Finset.univ) (fun k _ => b k))
    by_cases pd : 0 < d
    · have pos : 0 < radiusBound d h i := lt_of_lt_of_le (Nat.pos_of_ne_zero ri_ne) (ih x)
      exact h₁.trans (Nat.pow_le_pow_right (Nat.mul_pos pd pos) md)
    exact h₁.trans (by rw [show m = d by omega])

lemma fixed_edge (ne : A.index ≠ 0) (le : A.index ≤ h) (e : Γ.Adj x y) (i : ℕ) :
    (DD Γ A x y i).relIndex (stabilizer G x) ≤ radiusBound d h (i+1) := by
  let _ := D.fin x
  have t : ballKernel Γ A x (i+1) ≤ DD Γ A x y i :=
    le_inf (ball_sub (by omega)) (D.ball_le (by rw [dist_eq_one_iff_adj.mpr e]; omega))
  exact (relIndex_le_of_le_left t ri_ne).trans (D.fixed_radius ne le x _)

theorem large_radius [FaithfulSMul G V] [A.Normal]
    (ne : A.index ≠ 0) (le : A.index ≤ h) (e : Γ.Adj x y)
    (big : radiusBound d h (i+1) < Nat.card (stabilizer G x)) :
    ∃ r, i ≤ r ∧ Last Γ A r := by
  apply D.last_exists e
  intro t
  have c := D.fixed_edge ne le e i
  have eq := relIndex_mul_card (DD Γ A x y i) (stabilizer G x)
  rw [t,bot_inf_eq,card_bot,mul_one] at eq
  exact big.not_ge (eq.ge.trans (t ▸ c : (⊥ : Subgroup G).relIndex (stabilizer G x) ≤ _))

end Data
end GS
