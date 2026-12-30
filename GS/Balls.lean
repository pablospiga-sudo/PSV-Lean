module
public import GS.Orbit

/-! The finite estimates use only a bound on each degree. Moving an edge
is allowed to interchange its endpoints. No vertex transitivity is used. -/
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

lemma label (x : V) : ∃ k ≤ d, Nonempty (Γ.neighborSet x ≃ Fin k) := by
  obtain ⟨k,a,l,_⟩ := D.pair x
  exact ⟨k,a,⟨l⟩⟩

lemma star (x : V) : StarTransitiveAt Γ (⊤ : Subgroup G) x := by
  obtain ⟨_,_,a⟩ := D.pair x
  exact a.star

lemma dpos (e : Γ.Adj x y) : 1 ≤ d := by
  obtain ⟨_,l,a⟩ := D.pair x
  exact (a.neighbour e).trans_le l

lemma subdegree (e : Γ.Adj x y) : subdeg G x y ≤ d := by
  obtain ⟨_,l,a⟩ := D.pair x
  exact (a.subdegree e).le.trans l

lemma star_in (x : V) {H : Subgroup G} (le : stabilizer G x ≤ H) :
    StarTransitiveAt Γ H x := by
  intro y z hy hz
  obtain ⟨a,_,ax,ay⟩ := D.star x _ _ hy hz
  exact ⟨a,le (mem_stabilizer_iff.mpr ax),ax,ay⟩


lemma edge_move (e : Γ.Adj x y) (f : Γ.Adj u w) :
    ∃ t : G, (t • x = u ∧ t • y = w) ∨ (t • x = w ∧ t • y = u) := by
  let P (a : V) := ∀ b, Γ.Adj a b →
    ∃ t : G, (t • x = a ∧ t • y = b) ∨ (t • x = b ∧ t • y = a)
  suffices h : ∀ a, P a from h u w f
  refine spread D.conn (P := P) (x := x) ?_ ?_
  · intro b ab
    obtain ⟨g,_,tx,ty⟩ := D.star x _ _ e ab
    exact ⟨g,.inl ⟨tx,ty⟩⟩
  intro a b ab pa c bc
  obtain ⟨t,h⟩ := pa b ab
  obtain ⟨g,_,gb,ga⟩ := D.star b a c ab.symm bc
  refine ⟨g*t,?_⟩
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact .inr ⟨by rw [mul_smul,h,ga],by rw [mul_smul,k,gb]⟩
  exact .inl ⟨by rw [mul_smul,h,gb],by rw [mul_smul,k,ga]⟩

lemma stop [FaithfulSMul G V] (e : Γ.Adj x y) (N : Subgroup G)
    (n : N ≤ arcGroup A x y) (l : stabilizer G x ≤ normalizer (N : Set G))
    (l' : stabilizer G y ≤ normalizer (N : Set G)) : N = ⊥ :=
  propagation D.conn D.act e N (n.trans inf_le_right) (D.star_in _ l) (D.star_in _ l')

lemma dist (g : G) (x y : V) : Γ.dist (g • x) (g • y) = Γ.dist x y :=
  SimpleGraph.Iso.dist_eq (⟨MulAction.toPerm g, fun {_ _} => (D.act g _ _).symm⟩ : Γ ≃g Γ) x y

lemma ball_le (h : Γ.dist x y + i ≤ j) : ballKernel Γ A x j ≤ ballKernel Γ A y i := by
  intro g hg
  refine in_ball.mpr ⟨hg.1, ?_⟩
  intro z hz
  exact (in_ball.mp hg).2 z (D.conn.dist_triangle.trans ((Nat.add_le_add_left hz _).trans h))

lemma pre (h : x ≠ y) : ∃ v, Γ.Adj y v ∧ Γ.dist x v + 1 = Γ.dist x y := by
  obtain ⟨p,hp⟩ := D.conn.exists_walk_length_eq_dist y x
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ w _ a q =>
    rw [Walk.length_cons, dist_comm] at hp
    have le : Γ.dist x w ≤ q.length := by rw [dist_comm]; exact dist_le q
    have lo : Γ.dist x y ≤ Γ.dist x w + Γ.dist w y := D.conn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr a.symm] at lo
    exact ⟨w,a,by omega⟩

lemma finite_ball (x : V) (r : ℕ) : Finite (ballKernel Γ A x r) := by
  let _ := D.fin x
  exact finSub ball_stab

lemma finite_arc (x y : V) : Finite (arcGroup A x y) := by
  let _ := D.fin x
  exact finSub (show arcGroup A x y ≤ stabilizer G x from fun _ h => h.2.1)

variable [A.Normal]

lemma ball_conj (g a : G) (x : V) (i : ℕ) :
    g * a * g⁻¹ ∈ ballKernel Γ A (g • x) i ↔ a ∈ ballKernel Γ A x i := by
  constructor
  · intro h
    simpa only [inv_mul_cancel_left, inv_mul_cancel_right, mul_assoc, inv_mul_cancel, mul_one]
      using pull_ball D.act i g _ h
  · intro h
    have e : a ∈ ballKernel Γ A (g⁻¹ • (g • x)) i := by rwa [inv_smul_smul]
    simpa only [inv_inv] using pull_ball D.act i g⁻¹ a e

lemma ball_cj (g : G) (x : V) (r : ℕ) :
    cj g (ballKernel Γ A x r) = ballKernel Γ A (g • x) r := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact (D.ball_conj g a x r).mpr ha
  · intro a ha
    exact mem_map_equiv.mpr (pull_ball D.act r g a ha)

lemma ball_norm (x : V) (i : ℕ) :
    stabilizer G x ≤ normalizer (ballKernel Γ A x i : Set G) := by
  intro a ha
  apply mem_normalizer_iff_map_conj_eq.mpr
  have t := D.ball_cj a x i
  rw [mem_stabilizer_iff.mp ha] at t
  exact t

lemma kernel_in (e : Γ.Adj x y) : Inside (arcGroup A x y) (ballKernel Γ A x 1) :=
  ⟨ball_arc e, fun _ h => D.ball_norm x 1 h.2.1⟩

lemma dd_conj (g a : G) (x y : V) (i : ℕ) :
    g * a * g⁻¹ ∈ DD Γ A (g • x) (g • y) i ↔ a ∈ DD Γ A x y i :=
  and_congr (D.ball_conj _ _ _ _) (D.ball_conj _ _ _ _)

lemma dd_norm {g : G} (h : (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x)) (i : ℕ) :
    g ∈ normalizer (DD Γ A x y i : Set G) := by
  apply mem_normalizer_iff.mpr
  intro a
  have t := D.dd_conj g a x y i
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rwa [hx,hy,iff_comm] at t
  · rwa [hx,hy,dd_comm Γ A y x,iff_comm] at t


lemma dd_cj (g : G) (x y : V) (i : ℕ) :
    cj g (DD Γ A x y i) = DD Γ A (g • x) (g • y) i := by
  unfold DD
  rw [← D.ball_cj g x i,← D.ball_cj g y i]
  exact Subgroup.map_inf _ _ _ (MulAut.conj g).injective

lemma dd_move (e : Γ.Adj x y) (f : Γ.Adj u w) (i : ℕ) :
    ∃ g : G, cj g (DD Γ A x y i) = DD Γ A u w i := by
  obtain ⟨g,b⟩ := D.edge_move e f
  refine ⟨g,?_⟩
  rw [D.dd_cj]
  rcases b with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,dd_comm]

end Data
end GS
