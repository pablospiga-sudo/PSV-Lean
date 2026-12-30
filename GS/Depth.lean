module
public import GS.Balls
public import PSV.Depth

/-! The descending sequence must be taken on edges. Equalities of
orders at adjacent vertices are neither assumed nor needed. -/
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

lemma first_move {a : G} (h : Depth Γ A x i a) (pos : 1 ≤ i) :
    ∃ v w, Γ.dist x v = i ∧ Γ.dist x w + 1 = i ∧ Γ.Adj v w ∧
      a ∈ arcGroup A v w ∧ a ∉ ballKernel Γ A v 1 := by
  obtain ⟨z,hz,n⟩ := h.moved
  obtain ⟨v,e,t⟩ := D.pre (show x ≠ z by intro he; simp [he] at hz)
  have l : Γ.dist x v = i := by omega
  obtain ⟨w,f,b⟩ := D.pre (show x ≠ v by intro he; simp [he] at l; omega)
  exact ⟨v,w,l,b.trans l,f,⟨h.1.1,mem_stabilizer_iff.mpr ((in_ball.mp h.1).2 v l.le),
    mem_stabilizer_iff.mpr ((in_ball.mp h.1).2 w (by omega))⟩,
    fun k => n ((in_ball.mp k).2 z (dist_eq_one_iff_adj.mpr e.symm).le)⟩

lemma zero_ball (x : V) : ballKernel Γ A x 0 = A ⊓ stabilizer G x := by
  ext a
  rw [in_ball, mem_inf,mem_stabilizer_iff]
  simp [D.conn.dist_eq_zero_iff]


lemma near (L : Last Γ A r) (x : V) : ∃ y, Γ.Adj x y := by
  obtain ⟨u,v,e⟩ := L.edge
  refine spread D.conn (P := fun x => ∃ y, Γ.Adj x y) (x := u) ⟨v,e⟩ ?_ x
  exact fun a b h _ => ⟨a,h.symm⟩

lemma last_dead (L : Last Γ A r) (x : V) : ballKernel Γ A x (r+2) = ⊥ := by
  obtain ⟨y,e⟩ := D.near L x
  apply eq_bot_iff.mpr
  rw [← L.dead e]
  exact le_inf (ball_sub (by omega)) (D.ball_le (by rw [dist_eq_one_iff_adj.mpr e]; omega))


lemma finite_dd (x y : V) (j : ℕ) : Finite (DD Γ A x y j) := by
  let _ := D.finite_ball x j
  exact finSub (show DD Γ A x y j ≤ ballKernel Γ A x j from inf_le_left)

variable [A.Normal]

lemma card_dd (e : Γ.Adj x y) (f : Γ.Adj u w) (i : ℕ) :
    Nat.card (DD Γ A x y i) = Nat.card (DD Γ A u w i) := by
  obtain ⟨g,k⟩ := D.dd_move e f i
  rw [← k,card_cj]

lemma dd_normal_if_eq (e : Γ.Adj x y) (h : DD Γ A x y (j+1) = DD Γ A x y j) :
    stabilizer G x ≤ normalizer (DD Γ A x y j : Set G) := by
  intro g hg
  have t := (D.act g _ _).mp e
  have gx := mem_stabilizer_iff.mp hg
  rw [gx] at t
  apply mem_normalizer_iff_map_conj_eq.mpr
  change cj g (DD Γ A x y j) = DD Γ A x y j
  rw [D.dd_cj,gx]
  let _ := D.finite_dd x (g • y) j
  symm
  refine eq_of_le_of_card_ge ?_ (D.card_dd t e j).le
  refine le_inf inf_le_left ?_
  rw [← h]
  exact inf_le_left.trans (D.ball_le (by rw [dist_eq_one_iff_adj.mpr t]; omega))

variable [FaithfulSMul G V]
theorem last_exists (e : Γ.Adj x y) (live : DD Γ A x y i ≠ ⊥) :
    ∃ r, i ≤ r ∧ Last Γ A r := by
  classical
  have endp : ∃ s, DD Γ A x y s = ⊥ := by
    obtain ⟨s,hs⟩ := finite_detection (Γ := Γ) (A := A) (D.fin x)
    exact ⟨s,eq_bot_iff.mpr (inf_le_left.trans hs.le)⟩
  have de := Nat.find_spec endp
  have lo : i < Nat.find endp := by
    by_contra! h
    apply live
    exact eq_bot_iff.mpr ((inf_le_inf (ball_sub h) (ball_sub h)).trans de.le)
  let r := Nat.find endp - 1
  have step : r+1 = Nat.find endp := by unfold r; omega
  have mv {a b c f : V} (ea : Γ.Adj a b) (ec : Γ.Adj c f) {j : ℕ}
      (k : DD Γ A a b j = ⊥) : DD Γ A c f j = ⊥ := by
    obtain ⟨g,t⟩ := D.dd_move ea ec j
    rw [← t,k]
    exact map_bot _
  refine ⟨r,by omega,⟨⟨x,y,e⟩,fun f k => ?_,fun f => ?_⟩⟩
  · have := Nat.find_min' endp (mv f e k)
    omega
  rw [step]
  exact mv e f de


theorem dd_strict (L : Last Γ A r) (e : Γ.Adj x y) (le : j ≤ r) :
    DD Γ A x y (j+1) < DD Γ A x y j := by
  refine lt_of_le_of_ne (inf_le_inf (ball_sub (by omega)) (ball_sub (by omega))) ?_
  intro eq
  have k : DD Γ A x y j ≤ arcGroup A x y :=
    fun _ m => ⟨m.1.1,ball_stab m.1,ball_stab m.2⟩
  have t := D.stop e _ k (D.dd_normal_if_eq e eq)
    (by rw [dd_comm]; exact D.dd_normal_if_eq e.symm (by rw [dd_comm,dd_comm Γ A y x j,eq]))
  exact L.live e (eq_bot_iff.mpr ((inf_le_inf (ball_sub le) (ball_sub le)).trans t.le))

theorem lower_edge (L : Last Γ A r) (e : Γ.Adj x y) (j : ℕ) :
    2 ^ (r+1-j) ≤ Nat.card (DD Γ A x y j) := by
  generalize he : r+1-j = n
  induction n generalizing j with
  | zero =>
    let _ := D.finite_dd x y j
    rw [pow_zero]
    exact Nat.card_pos
  | succ n ih =>
    let _ := D.finite_dd x y j
    have le : j ≤ r := by omega
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 (ih (j+1) (by omega))).trans (gap (D.dd_strict L e le))

theorem lower (L : Last Γ A r) (x : V) (j : ℕ) :
    2 ^ (r+1-j) ≤ Nat.card (ballKernel Γ A x j) := by
  obtain ⟨y,e⟩ := D.near L x
  let _ := D.finite_ball x j
  exact (D.lower_edge L e j).trans (card_sub inf_le_left)

end Data
end GS
