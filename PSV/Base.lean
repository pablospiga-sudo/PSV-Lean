module

public import PSV.Depth
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

noncomputable def subdeg (G : Type v) [Group G] [MulAction G V] (x y : V) :=
  (stabilizer G y).relIndex (stabilizer G x)

lemma restrict_bound (H : Subgroup G) {l m : ℕ}
    (c : H.relIndex E ≤ l) (u : Nat.card ↥(H ⊓ E) ≤ m) : Nat.card E ≤ l * m :=
  (relIndex_mul_card H E).ge.trans (Nat.mul_le_mul c u)

namespace Data
variable (D : Data Γ A d)
include D

lemma dpos (e : Γ.Adj x y) : 1 ≤ d := by
  obtain ⟨l⟩ := D.label x
  exact Nat.zero_lt_of_lt (l ⟨y,e⟩).isLt

lemma subdegree (e : Γ.Adj x y) : subdeg G x y ≤ d := by
  obtain ⟨l⟩ := D.label x
  let H := stabilizer G x
  have inside : orbit H y ⊆ Γ.neighborSet x := by
    rintro _ ⟨g,rfl⟩
    have t := (D.act g.val _ _).mp e
    rw [mem_stabilizer_iff.mp g.property] at t
    exact t
  change (stabilizer H y).index ≤ d
  rw [index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer H y)]
  simpa using Nat.card_le_card_of_injective (fun z : orbit H y => l ⟨z.val,inside z.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : Γ.neighborSet x => z.val) (l.injective h)))

lemma path_cost (x u : V) (j : ℕ) :
    (stabilizer G u).relIndex (ballKernel Γ A x j) ≤ d ^ (Γ.dist x u - j) := by
  generalize he : Γ.dist x u - j = n
  induction n generalizing u with
  | zero =>
    rw [relIndex_eq_one.mpr (show ballKernel Γ A x j ≤ stabilizer G u from
      fun _ h => mem_stabilizer_iff.mpr ((in_ball.mp h).2 u (by omega))),pow_zero]
  | succ n ih =>
    obtain ⟨v,e,t⟩ := D.pre (show x ≠ u by intro h; simp [h] at he)
    let _ := D.fin v
    let _ := D.finite_ball x j
    rw [pow_succ]
    exact (triangle _ (stabilizer G v) _).trans
      (Nat.mul_le_mul (ih v (by omega)) (D.subdegree e.symm))

lemma subdeg_triangle (x y z : V) : subdeg G x z ≤ subdeg G x y * subdeg G y z := by
  let _ := D.fin x
  let _ := D.fin y
  exact triangle _ _ _

variable [IsPretransitive G V]

lemma subdeg_symm (x y : V) : subdeg G x y = subdeg G y x := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  let _ := D.fin x
  let _ := finSub (show stabilizer G (g • x) ⊓ stabilizer G x ≤ stabilizer G x from inf_le_right)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(stabilizer G (g • x) ⊓ stabilizer G x)))
  unfold subdeg
  rw [relIndex_mul_card,inf_comm,relIndex_mul_card,← cj_stab,card_cj]

variable [FaithfulSMul G V]

lemma base_lists {a : G} {m s : ℕ} (hm : 1 ≤ m) (ha : cl (stabilizer G u) a ≤ m)
    (e : Γ.Adj x y) (l : Γ.dist u x = s) (h : a ∈ arcGroup A x y)
    (ne : a ∉ ballKernel Γ A x 1) (le : H ≤ ballKernel Γ A x j)
    (fy : H ≤ stabilizer G y) :
    Nat.card H ≤ (d^(s+1-j)*m)^(2*(d-1)) := by
  let _ := D.finite_ball x j
  let _ := finSub le
  have dp := D.dpos e
  apply D.list_bound e h ne (le_inf (le.trans ball_stab) fy)
    (Nat.mul_pos (pow_pos dp _) hm)
  intro g hg
  have t : Γ.dist x (g • u) ≤ s+1 := by
    have b : Γ.dist (g • x) (g • u) = s := by rw [D.dist,dist_comm,l]
    apply (D.conn.dist_triangle (v := g • x)).trans
    rcases hg with k|k <;> rw [k] at b ⊢
    · simp [b]
    rw [dist_eq_one_iff_adj.mpr e,b,add_comm]
  let _ := D.fin (g • u)
  have c := D.path_cost x (g • u) j
  have c' := (relIndex_le_of_le_right le (ri_ne (K := stabilizer G (g • u)))).trans c
  apply (triangle H (stabilizer G (g • u)) _).trans
  apply Nat.mul_le_mul (c'.trans (Nat.pow_le_pow_right dp (Nat.sub_le_sub_right t j)))
  change cl (stabilizer G (g • u)) _ ≤ m
  rw [← cj_stab,cl_cj]
  exact ha

variable [A.Normal]

theorem mass_at {a : G} {m s : ℕ} (hm : 1 ≤ m) (ha : cl (stabilizer G u) a ≤ m)
    (h : Depth Γ A u s a) (pos : 1 ≤ s) (j : ℕ) :
    Nat.card (ballKernel Γ A u j) ≤ d*(d^(s+1-j)*m)^(2*(d-1)) := by
  obtain ⟨v,w,l,_,e,k,ne⟩ := D.first_move h pos
  let _ := D.fin v
  let _ := D.finite_ball v j
  rw [D.card_ball u v]
  exact restrict_bound (stabilizer G w)
    ((relIndex_le_of_le_right ball_stab ri_ne).trans (D.subdegree e))
    (D.base_lists hm ha e l k ne inf_le_right inf_le_left)

theorem small_at {a : G} {m s : ℕ} (hm : 1 ≤ m) (ha : cl (stabilizer G u) a ≤ m)
    (h : Depth Γ A u s a) (pos : 1 ≤ s) :
    Nat.card (ballKernel Γ A u s) ≤ (d*m)^(2*(d-1)) := by
  obtain ⟨v,w,l,_,e,k,ne⟩ := D.first_move h pos
  rw [D.card_ball u v]
  have fy : ballKernel Γ A v s ≤ stabilizer G w :=
    fun _ h' => (ball_arc e (ball_sub pos h')).2.2
  simpa using D.base_lists hm ha e l k ne le_rfl fy

/-- The order bound applies to the whole generated subgroup. -/
theorem small_classes (L : Last Γ A r) (x : V) {m : ℕ} (hm : 1 ≤ m) :
    let T := Subgroup.closure {a : G | a ∈ ballKernel Γ A x 1 ∧ cl (stabilizer G x) a ≤ m}
    T ≤ ballKernel Γ A x (r+1-Nat.log 2 ((d*m)^(2*(d-1)))) ∧
      Nat.card T ≤ (d*m)^(2*(d-1)) := by
  classical
  intro T
  let S := {a : G | a ∈ ballKernel Γ A x 1 ∧ cl (stabilizer G x) a ≤ m}
  by_cases k : ∃ s, ∃ a ∈ S, a ∉ ballKernel Γ A x (s+1)
  · let s := Nat.find k
    obtain ⟨a,ma,na⟩ := Nat.find_spec k
    change a ∉ ballKernel Γ A x (s+1) at na
    have pos : 1 ≤ s := by
      by_contra! h
      rw [show s = 0 by omega] at na
      exact na ma.1
    have contain : T ≤ ballKernel Γ A x s := by
      apply (Subgroup.closure_le _ ).mpr
      intro b hb
      by_contra n
      have l : s ≤ s-1 := Nat.find_min' k ⟨b,hb,by rwa [Nat.sub_add_cancel pos]⟩
      omega
    have dep : Depth Γ A x s a := ⟨contain (Subgroup.subset_closure ma),na⟩
    have size := D.small_at hm ma.2 dep pos
    have dist := Nat.le_log_of_pow_le (by decide : 1 < 2) ((D.lower L x s).trans size)
    let _ := D.finite_ball x s
    exact ⟨contain.trans (ball_sub (by omega)),(card_sub contain).trans size⟩
  have trivial : T = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← D.last_dead L x]
    exact (Subgroup.closure_le _ ).mpr (fun a ha => Classical.byContradiction fun n => k ⟨r+1,a,ha,n⟩)
  obtain ⟨y,e⟩ := D.near L x
  rw [trivial,card_bot]
  exact ⟨bot_le,pow_pos (Nat.mul_pos (D.dpos e) hm) _⟩

end Data
end PSV
