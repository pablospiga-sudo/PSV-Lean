module

public import PSV.Class

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

lemma card_sub (le : H ≤ E) [Finite E] : Nat.card H ≤ Nat.card E :=
  Nat.card_le_card_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

lemma gap (le : H < E) [Finite E] : 2 * Nat.card H ≤ Nat.card E := by
  have n : H.relIndex E ≠ 1 := mt relIndex_eq_one.mp le.not_ge
  have t := ri_ne (H := E) (K := H)
  have e := relIndex_mul_card H E
  rw [inf_eq_left.mpr le.le] at e
  exact (Nat.mul_le_mul_right _ (show 2 ≤ H.relIndex E by omega)).trans e.le

structure Last (Γ : SimpleGraph V) (A : Subgroup G) (r : ℕ) : Prop where
  edge : ∃ x y, Γ.Adj x y
  live : ∀ {x y}, Γ.Adj x y → DD Γ A x y r ≠ ⊥
  dead : ∀ {x y}, Γ.Adj x y → DD Γ A x y (r+1) = ⊥

def Depth (Γ : SimpleGraph V) (A : Subgroup G) (x : V) (i : ℕ) (a : G) : Prop :=
  a ∈ ballKernel Γ A x i ∧ a ∉ ballKernel Γ A x (i+1)

theorem finite_detection [FaithfulSMul G V] (fin : Finite (stabilizer G x)) :
    ∃ r : ℕ, ballKernel Γ A x r = ⊥ := by
  classical
  have witnesses : ∀ g : stabilizer G x, ∃ w : V, g.val • w = w → g.val = 1 := by
    intro g
    by_cases h : g.val = 1
    · exact ⟨x, fun _ => h⟩
    by_contra! contra
    exact h (FaithfulSMul.eq_of_smul_eq_smul (α := V) fun w => by
      simpa only [one_smul] using (contra w).1)
  choose w hw using witnesses
  obtain ⟨r, hr⟩ := (Set.finite_range (fun g => Γ.dist x (w g))).bddAbove
  refine ⟨r, (Subgroup.eq_bot_iff_forall _).mpr ?_⟩
  intro g hg
  let t : stabilizer G x := ⟨g, ball_stab hg⟩
  exact hw t ((in_ball.mp hg).2 _ (hr ⟨t, rfl⟩))

lemma Depth.moved {a : G} (h : Depth Γ A x i a) :
    ∃ z, Γ.dist x z = i+1 ∧ a • z ≠ z := by
  by_contra! no
  apply h.2
  refine in_ball.mpr ⟨h.1.1, fun z hz => ?_⟩
  rcases hz.eq_or_lt with l | l
  · exact no z l
  exact (in_ball.mp h.1).2 z (by omega)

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

variable [IsPretransitive G V]

lemma near (L : Last Γ A r) (x : V) : ∃ y, Γ.Adj x y := by
  obtain ⟨u,v,e⟩ := L.edge
  obtain ⟨g,hg⟩ := exists_smul_eq G u x
  exact ⟨g • v, by rw [← hg]; exact (D.act g _ _).mp e⟩

lemma last_dead (L : Last Γ A r) (x : V) : ballKernel Γ A x (r+2) = ⊥ := by
  obtain ⟨y,e⟩ := D.near L x
  apply eq_bot_iff.mpr
  rw [← L.dead e]
  exact le_inf (ball_sub (by omega)) (D.ball_le (by rw [dist_eq_one_iff_adj.mpr e]; omega))

variable [A.Normal]

omit [IsPretransitive G V] in
lemma dd_cj (g : G) (x y : V) (i : ℕ) :
    cj g (DD Γ A x y i) = DD Γ A (g • x) (g • y) i := by
  unfold DD
  rw [← D.ball_cj g x i,← D.ball_cj g y i]
  exact Subgroup.map_inf _ _ _ (MulAut.conj g).injective

lemma card_ball (x y : V) (i : ℕ) :
    Nat.card (ballKernel Γ A x i) = Nat.card (ballKernel Γ A y i) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [← D.ball_cj,card_cj]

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
    obtain ⟨g,rfl,rfl⟩ := D.arc_move ea ec
    rw [← D.dd_cj,k]
    exact map_bot _
  refine ⟨r,by omega,⟨⟨x,y,e⟩,fun f k => ?_,fun f => ?_⟩⟩
  · have := Nat.find_min' endp (mv f e k)
    omega
  rw [step]
  exact mv e f de

theorem ball_strict (L : Last Γ A r) (x : V) (le : j ≤ r) :
    ballKernel Γ A x (j+1) < ballKernel Γ A x j := by
  obtain ⟨y,e⟩ := D.near L x
  let _ := D.finite_ball y j
  refine lt_of_le_of_ne (ball_sub (by omega)) fun k => ?_
  have h : ballKernel Γ A x j ≤ ballKernel Γ A y j := by
    rw [← k]
    exact D.ball_le (by rw [dist_eq_one_iff_adj.mpr e]; omega)
  have eq := eq_of_le_of_card_ge h (D.card_ball y x j).le
  have t := D.stop e (ballKernel Γ A x j)
    (k.ge.trans ((ball_sub (by omega)).trans (ball_arc e))) (D.ball_norm _ _)
    (by rw [eq]; exact D.ball_norm _ _)
  exact L.live e (eq_bot_iff.mpr (inf_le_left.trans ((ball_sub le).trans t.le)))

theorem lower (L : Last Γ A r) (x : V) (j : ℕ) :
    2 ^ (r+1-j) ≤ Nat.card (ballKernel Γ A x j) := by
  generalize he : r+1-j = n
  induction n generalizing j with
  | zero =>
    let _ := D.finite_ball x j
    rw [pow_zero]
    exact Nat.card_pos
  | succ n ih =>
    let _ := D.finite_ball x j
    have le : j ≤ r := by omega
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 (ih (j+1) (by omega))).trans (gap (D.ball_strict L x le))

end Data
end PSV
