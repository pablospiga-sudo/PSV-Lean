module
public import GS.Lists
public import GS.Radius

/-! Estimates for small classes on the two types. The list is based at
a neighbour of the first movement. To change type costs one ball layer
and at most one local degree. -/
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
variable (D : Data Γ A d)
include D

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


variable [FaithfulSMul G V]
lemma base_lists (br : Branch Γ) {a : G} {m s : ℕ} (hm : 1 ≤ m)
    (ha : cl (stabilizer G u) a ≤ m) (e : Γ.Adj x y) (l : Γ.dist u x = s)
    (h : a ∈ arcGroup A x y) (ne : a ∉ ballKernel Γ A x 1)
    (le : H ≤ ballKernel Γ A y j) :
    Nat.card H ≤ (d^(s+1-j)*m)^cost d := by
  let _ := D.finite_ball y j
  let _ := finSub le
  have dp := D.dpos e
  apply D.list_bound br e h ne (le.trans ball_stab) (Nat.mul_pos (pow_pos dp _) hm)
  intro g t gx ty
  have bound : Γ.dist y ((t*g) • u) ≤ s+1 := by
    have b : Γ.dist ((t*g) • x) ((t*g) • u) = s := by rw [D.dist,dist_comm,l]
    have f : Γ.Adj y ((t*g) • x) := by
      rw [mul_smul,gx]
      exact ty ▸ (D.act t _ _).mp e.symm
    exact (D.conn.dist_triangle (v := (t*g) • x)).trans
      (by rw [dist_eq_one_iff_adj.mpr f,b,add_comm])
  let _ := D.fin ((t*g) • u)
  have c := D.path_cost y ((t*g) • u) j
  have c' := (relIndex_le_of_le_right le (ri_ne (K := stabilizer G ((t*g) • u)))).trans c
  apply (triangle H (stabilizer G ((t*g) • u)) _).trans
  apply Nat.mul_le_mul (c'.trans (Nat.pow_le_pow_right dp (Nat.sub_le_sub_right bound j)))
  change cl (stabilizer G ((t*g) • u)) _ ≤ m
  rw [← cj_stab,cl_cj]
  exact ha


variable [A.Normal]

omit [FaithfulSMul G V] in
lemma transfer_size (e : Γ.Adj x y) (f : Γ.Adj u w) (j : ℕ) :
    Nat.card (ballKernel Γ A u j) ≤ d * Nat.card (ballKernel Γ A y (j-1)) := by
  let _ := D.fin x
  let _ := D.fin y
  let _ := D.finite_ball y (j-1)
  have dp := D.dpos e
  obtain ⟨g,b⟩ := D.edge_move e f
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← D.ball_cj,card_cj]
    by_cases hj : j = 0
    · let _ := D.finite_ball x j
      refine restrict_bound (stabilizer G y)
        ((relIndex_le_of_le_right ball_stab ri_ne).trans (D.subdegree e)) (card_sub ?_)
      exact fun _ a => in_ball.mpr ⟨a.2.1,fun v hv => by
        have := D.conn.dist_eq_zero_iff.mp (show Γ.dist y v = 0 by omega)
        rw [← this];exact mem_stabilizer_iff.mp a.1⟩
    exact (card_sub (D.ball_le (by rw [dist_eq_one_iff_adj.mpr e];omega :
      Γ.dist x y + (j-1) ≤ j))).trans (Nat.le_mul_of_pos_left _ dp)
  rw [← D.ball_cj,card_cj]
  exact (card_sub (ball_sub (Nat.sub_le j 1))).trans (Nat.le_mul_of_pos_left _ dp)

theorem mass_at (br : Branch Γ) {a : G} {m s : ℕ} (hm : 1 ≤ m)
    (ha : cl (stabilizer G u) a ≤ m) (h : Depth Γ A u s a)
    (pos : 1 ≤ s) (j : ℕ) (z : V) :
    Nat.card (ballKernel Γ A z j) ≤ d*(d^(s+2-j)*m)^cost d := by
  obtain ⟨v,w,l,_,e,k,ne⟩ := D.first_move h pos
  obtain ⟨q,f⟩ := spread D.conn (P := fun x => ∃ y, Γ.Adj x y) (x := v) ⟨w,e⟩
    (fun a b t _ => ⟨a,t.symm⟩) z
  apply (D.transfer_size e f j).trans
  apply Nat.mul_le_mul_left
  apply (D.base_lists br hm ha e l k ne (le_refl (ballKernel Γ A w (j-1)))).trans
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (D.dpos e) (by omega))) _

theorem small_at (br : Branch Γ) {a : G} {m s : ℕ} (hm : 1 ≤ m)
    (ha : cl (stabilizer G u) a ≤ m) (h : Depth Γ A u s a) (pos : 1 ≤ s) :
    Nat.card (ballKernel Γ A u s) ≤ d*(d^2*m)^cost d := by
  simpa only [Nat.add_sub_cancel_left] using D.mass_at br hm ha h pos s u

/-- The order bound applies to the whole generated subgroup. -/
theorem small_classes (br : Branch Γ) (L : Last Γ A r) (x : V) {m : ℕ} (hm : 1 ≤ m) :
    let T := Subgroup.closure {a : G | a ∈ ballKernel Γ A x 1 ∧ cl (stabilizer G x) a ≤ m}
    T ≤ ballKernel Γ A x (r+1-Nat.log 2 ((d*(d^2*m)^cost d))) ∧
      Nat.card T ≤ (d*(d^2*m)^cost d) := by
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
    have size := D.small_at br hm ma.2 dep pos
    have dist := Nat.le_log_of_pow_le (by decide : 1 < 2) ((D.lower L x s).trans size)
    let _ := D.finite_ball x s
    exact ⟨contain.trans (ball_sub (by omega)),(card_sub contain).trans size⟩
  have trivial : T = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← D.last_dead L x]
    exact (Subgroup.closure_le _ ).mpr (fun a ha => Classical.byContradiction fun n => k ⟨r+1,a,ha,n⟩)
  obtain ⟨y,e⟩ := D.near L x
  rw [trivial,card_bot]
  exact ⟨bot_le,Nat.mul_pos (D.dpos e) (pow_pos (Nat.mul_pos (pow_pos (D.dpos e) _) hm) _)⟩

end Data
end GS
