module
public import GS.Mass

/-! Skipping one layer removes the parity constraint. Move the last edge of
a segment to an edge at x. One of its ends goes to x, giving an element
of depth at most r-i+1 in W_i(x). The elements of W_{i-2}(x) have depth
at least r-i+2. -/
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

lemma towards (h : i ≤ Γ.dist x z) :
    ∃ v, Γ.dist x v ≤ i ∧ Γ.dist v z + i = Γ.dist x z := by
  induction i with
  | zero => exact ⟨x,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨v,t,l⟩ := ih (by omega)
    obtain ⟨w,e,s⟩ := D.pre (show z ≠ v by intro eq; subst v; simp at l; omega)
    have a : Γ.dist x w ≤ Γ.dist x v + Γ.dist v w := D.conn.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at a
    rw [show Γ.dist z w = Γ.dist w z from dist_comm,
        show Γ.dist z v = Γ.dist v z from dist_comm] at s
    exact ⟨w,by omega,by omega⟩


variable [A.Normal] [Fact p.Prime]

lemma deep_seed (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p) :
    ∃ (u y : V) (a : G), Γ.Adj u y ∧ a ∈ Seed Γ A p r u y ∧ Depth Γ A u r a := by
  obtain ⟨u,y,e⟩ := L.edge
  obtain ⟨a,m,_,t⟩ := D.seed_depth L pos P e
  rcases t with t|t
  · exact ⟨u,y,a,e,m,t⟩
  exact ⟨y,u,a,e.symm,seed_symm m,t⟩

lemma layer_skip (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p)
    (x : V) (hi : i+2 ≤ r) : Layer Γ A p r x i < Layer Γ A p r x (i+2) := by
  obtain ⟨u,y,a,e,m,dep⟩ := D.deep_seed L pos P
  obtain ⟨z,t,mv⟩ := dep.moved
  obtain ⟨v,h,l⟩ := D.towards (show i+2 ≤ Γ.dist u z by omega)
  have f : Γ.dist u z ≤ Γ.dist u v + Γ.dist v z := D.conn.dist_triangle
  obtain ⟨w,j,k⟩ := D.pre (show u ≠ v by intro eq; rw [eq,dist_self] at f;rw [eq] at l;omega)
  have b : Γ.dist w z ≤ Γ.dist w v + Γ.dist v z := D.conn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr j.symm] at b
  obtain ⟨x',ex⟩ := D.near L x
  obtain ⟨g,both⟩ := D.edge_move j ex
  have witness (v' : V) (q : g • v' = x) (near : Γ.dist u v' ≤ i+2)
      (far : Γ.dist v' z ≤ r-i) : ¬ Layer Γ A p r x (i+2) ≤ Layer Γ A p r x i := by
    intro inc
    have mem : g*a*g⁻¹ ∈ Layer Γ A p r x (i+2) :=
      in_layer (by rw [← q,D.dist,dist_comm]; exact near) ((D.act g u y).mp e)
        (D.seed_transport g m)
    have h' := D.layer_ball (by omega : i ≤ r) (inc mem)
    rw [← q] at h'
    exact mv ((in_ball.mp ((D.ball_conj g a v' _).mp h')).2 z far)
  refine lt_of_le_not_ge (layer_mono (by omega)) ?_
  rcases both with ⟨s,_⟩|⟨_,s⟩
  · exact witness v s h (by omega)
  exact witness w s (by omega) (by omega)

lemma block_live (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p) (x : V) :
    Block Γ A p r x ≠ ⊥ := by
  obtain ⟨y,e⟩ := D.near L x
  obtain ⟨a,m,ne,_⟩ := D.seed_depth L pos P e
  have u : a ∈ Block Γ A p r x := in_layer (by simp) e m
  intro t
  exact ne (mem_bot.mp (t ▸ u : a ∈ (⊥ : Subgroup G)))

/-- Slightly stronger at odd indices than the estimate in (2.4). -/
theorem rank_lower (L : Last Γ A r) (pos : 2 ≤ r) (P : EdgeP Γ A p)
    (x : V) (hi : 2*i+3 ≤ r) : p^(i/2+1) ≤ Nat.card (Layer Γ A p r x i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let _ := D.layer_finite x (by omega : i ≤ r) p
    have hp := (Fact.out : p.Prime).one_lt
    by_cases small : i < 2
    · have ne := ne_by_le (D.block_live L pos P x) (layer_mono (Nat.zero_le i))
      rw [show i/2 = 0 by omega,zero_add,pow_one]
      exact Nat.le_of_dvd Nat.card_pos
        ((D.layer_pg hi x p).card_eq_or_dvd.resolve_left (mt Subgroup.card_eq_one.mp ne))
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (D.layer_pg hi x p)
    have l := D.layer_skip L pos P x (by omega : i-2+2 ≤ r)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at l
    have lt : Nat.card (Layer Γ A p r x (i-2)) < Nat.card (Layer Γ A p r x i) :=
      lt_of_not_ge (fun h => l.ne (eq_of_le_of_card_ge l.le h))
    rw [hn] at lt ⊢
    have q := (Nat.pow_lt_pow_iff_right hp).mp
      ((ih (i-2) (by omega) (by omega)).trans_lt lt)
    exact Nat.pow_le_pow_right (by omega) (by omega)

end Data
end GS
