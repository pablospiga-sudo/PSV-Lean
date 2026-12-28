module

public import PSV.Layers

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

def massBase (d h : ℕ) := h * d * (d-1).factorial^2
def rateBase (d h : ℕ) := d * (d * massBase d h)^(2*(d-1))

lemma mass_pos {h : ℕ} (a : 1 ≤ d) (b : 1 ≤ h) : 1 ≤ massBase d h :=
  Nat.mul_pos (Nat.mul_pos b a) (pow_pos (Nat.factorial_pos _) _)

lemma mass_compare {h : ℕ} (hd : 2 ≤ d) :
    massBase d h ≤ h * d.factorial * (d-1).factorial^d := by
  have t := Nat.factorial_succ (d-1)
  rw [Nat.sub_add_cancel (by omega)] at t
  unfold massBase
  rw [t,← mul_assoc h]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
    (Nat.pow_le_pow_right (Nat.factorial_pos _) hd)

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

variable [A.Normal] [IsPretransitive G V] [Fact p.Prime]

theorem layer_depth (L : Last Γ A r) (pos : 1 ≤ r) (P : EdgeP Γ A p)
    (x : V) (hi : i ≤ r) :
    ∃ a ∈ Layer Γ A p r x i, Depth Γ A x (r-i) a := by
  obtain ⟨u,y,e⟩ := L.edge
  obtain ⟨a,m,dep⟩ := D.seed_depth L pos P e
  obtain ⟨z,t,mv⟩ := dep.moved
  obtain ⟨v,h,l⟩ := D.towards (show i ≤ Γ.dist u z by omega)
  obtain ⟨g,rfl⟩ := exists_smul_eq G v x
  have b : g*a*g⁻¹ ∈ Layer Γ A p r (g • v) i :=
    in_layer (by rw [D.dist,dist_comm]; exact h) ((D.act g u y).mp e) (D.seed_transport g m)
  refine ⟨_,b,D.layer_ball hi b,fun k => mv ?_⟩
  have f := (D.ball_conj g a v (r-i+1)).mp k
  exact (in_ball.mp f).2 z (by omega)

theorem layer_strict (L : Last Γ A r) (pos : 1 ≤ r) (P : EdgeP Γ A p)
    (x : V) (hi : i+1 ≤ r) : Layer Γ A p r x i < Layer Γ A p r x (i+1) := by
  obtain ⟨a,m,dep⟩ := D.layer_depth L pos P x hi
  exact lt_of_le_not_ge (layer_mono (by omega)) (fun k =>
    dep.2 (ball_sub (by omega) (D.layer_ball (by omega : i ≤ r) (k m))))

theorem rank_lower (L : Last Γ A r) (pos : 1 ≤ r) (P : EdgeP Γ A p)
    (x : V) (hi : 2*i+2 ≤ r) : p^(i+1) ≤ Nat.card (Layer Γ A p r x i) := by
  induction i with
  | zero =>
    let _ := D.layer_finite x (by omega : 0 ≤ r) p
    have ne : Layer Γ A p r x 0 ≠ ⊥ := by
      obtain ⟨a,m,dep⟩ := D.layer_depth L pos P x (Nat.zero_le r)
      intro b
      rw [b,mem_bot] at m
      exact dep.2 (m.symm ▸ one_mem _)
    rw [pow_one]
    exact Nat.le_of_dvd Nat.card_pos
      ((D.layer_pg hi x p).card_eq_or_dvd.resolve_left (mt Subgroup.card_eq_one.mp ne))
  | succ i ih =>
    let _ := D.layer_finite x (by omega : i+1 ≤ r) p
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (D.layer_pg hi x p)
    have lt : Nat.card (Layer Γ A p r x i) < Nat.card (Layer Γ A p r x (i+1)) := by
      have s := D.layer_strict L pos P x (by omega : i+1 ≤ r)
      exact lt_of_not_ge (fun h => s.ne (eq_of_le_of_card_ge s.le h))
    rw [hn] at lt ⊢
    have hp := (Fact.out : p.Prime).one_lt
    exact Nat.pow_le_pow_right (by omega)
      ((Nat.pow_lt_pow_iff_right hp).mp ((ih (by omega)).trans_lt lt))

variable [FaithfulSMul G V] {h : ℕ}

theorem mass (L : Last Γ A r) (pos : 1 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) (j : ℕ) :
    Nat.card (ballKernel Γ A x j) ≤ d * (d^(r+1-j) * massBase d h)^(2*(d-1)) := by
  obtain ⟨q,hq,_,P⟩ := D.common_prime L pos
  let _ := Fact.mk hq
  obtain ⟨y,e⟩ := D.near L x
  obtain ⟨a,m,t⟩ := D.seed_depth L pos P e
  exact D.mass_at (mass_pos (D.dpos e) (by omega)) (D.seed_class ne le e m) t pos j

theorem geometric (L : Last Γ A r) (pos : 1 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) (hj : j ≤ r) :
    Nat.card (ballKernel Γ A x j) ≤ rateBase d h ^ (r+1-j) := by
  apply (D.mass L pos ne le x j).trans
  unfold rateBase
  rw [mul_pow d _ (r+1-j),← pow_mul, mul_comm (2*(d-1)),pow_mul _ (r+1-j) (2*(d-1)),
    mul_pow d (massBase d h) (r+1-j)]
  exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)) _)

theorem layer_upper (L : Last Γ A r) (pos : 1 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) (p : ℕ) (hi : i ≤ r) :
    Nat.card (Layer Γ A p r x i) ≤ rateBase d h ^ (i+1) := by
  let _ := D.finite_ball x (r-i)
  apply (card_sub (D.layer_ball hi)).trans
  simpa only [show r+1-(r-i) = i+1 by omega] using
    D.geometric L pos ne le x (show r-i ≤ r by omega)

end Data
end PSV
