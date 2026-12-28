module

public import PSV.Seed

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

def Layer (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x : V) (i : ℕ) :=
  Subgroup.closure {a | ∃ u y, Γ.dist x u ≤ i ∧ Γ.Adj u y ∧ a ∈ Seed Γ A p r u y}

abbrev Block (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x : V) :=
  Layer Γ A p r x 0

lemma in_layer {a : G} (t : Γ.dist x u ≤ i) (e : Γ.Adj u y) (m : a ∈ Seed Γ A p r u y) :
    a ∈ Layer Γ A p r x i := Subgroup.subset_closure ⟨u,y,t,e,m⟩

lemma layer_mono (h : i ≤ j) : Layer Γ A p r x i ≤ Layer Γ A p r x j := by
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,y,t,e,m⟩
  exact in_layer (t.trans h) e m

namespace Data
variable (D : Data Γ A d)
include D

lemma block_le_iff : Block Γ A p r x ≤ H ↔ ∀ y, Γ.Adj x y → Seed Γ A p r x y ⊆ H := by
  refine ⟨fun h y e _ m => h (in_layer (by simp) e m),?_⟩
  intro h
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,y,t,e,m⟩
  obtain rfl := D.conn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero t)
  exact h y e m

lemma layers_from (t : Γ.dist x y + i ≤ j) :
    Layer Γ A p r y i ≤ Layer Γ A p r x j := by
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,w,b,e,m⟩
  exact in_layer (D.conn.dist_triangle.trans ((Nat.add_le_add_left b _).trans t)) e m

lemma layer_le_iff : Layer Γ A p r x i ≤ H ↔ ∀ u, Γ.dist x u ≤ i → Block Γ A p r u ≤ H := by
  refine ⟨fun h u t => (D.layers_from (by simpa using t)).trans h,?_⟩
  intro h
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,y,t,e,m⟩
  exact (D.block_le_iff.mp (h u t)) y e m

lemma layer_ball (hi : i ≤ r) : Layer Γ A p r x i ≤ ballKernel Γ A x (r-i) := by
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,y,t,_,m⟩
  exact D.ball_le (by rw [dist_comm]; omega : Γ.dist u x + (r-i) ≤ r) m.1.1

lemma block_ball : Block Γ A p r x ≤ ballKernel Γ A x r :=
  D.layer_ball (Nat.zero_le r)

lemma layer_finite (x : V) (hi : i ≤ r) (p : ℕ) : Finite (Layer Γ A p r x i) := by
  let _ := D.finite_ball x (r-i)
  exact finSub (D.layer_ball hi)

lemma block_cent : Block Γ A p r x ≤ centralizer (ballKernel Γ A x 2 : Set G) := by
  apply D.block_le_iff.mpr
  intro y e a m
  have t : ballKernel Γ A x 2 ≤ DD Γ A x y 1 :=
    le_inf (ball_sub (by decide)) (D.ball_le (by rw [dist_eq_one_iff_adj.mpr e]))
  exact centralizer_le t m.2.1

theorem cross (h : i+j+2 ≤ r) (x : V) (p : ℕ) :
    Layer Γ A p r x i ≤ centralizer (Layer Γ A p r x j : Set G) := by
  apply D.layer_le_iff.mpr
  intro u t
  exact D.block_cent.trans (centralizer_le
    ((D.layer_ball (by omega : j ≤ r)).trans (D.ball_le (by omega))))

theorem exponent (h : 2*i+2 ≤ r) {a : G} (m : a ∈ Layer Γ A p r x i) : a^p = 1 := by
  have c := D.cross (by omega : i+i+2 ≤ r) x p
  refine Subgroup.closure_induction (p := fun b _ => b^p = 1) ?_ (one_pow _) ?_ ?_ m
  · rintro b ⟨u,y,_,_,s⟩
    exact s.2.2
  · intro b f hb hf e k
    have q : Commute b f := mem_centralizer_iff.mp (c hf) _ hb
    rw [q.mul_pow,e,k,one_mul]
  intro b _ e
  rw [inv_pow,e,inv_one]

lemma layer_pg (h : 2*i+2 ≤ r) (x : V) (p : ℕ) : IsPGroup p (Layer Γ A p r x i) := by
  intro a
  exact ⟨1,Subtype.ext (show a.val^(p^1) = 1 by rw [pow_one]; exact D.exponent h a.property)⟩

variable [A.Normal]

lemma layer_push (g : G) (p r i : ℕ) (x : V) :
    cj g (Layer Γ A p r x i) ≤ Layer Γ A p r (g • x) i := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  rintro a ⟨u,y,t,e,m⟩
  exact in_layer ((D.dist g x u).le.trans t) ((D.act g u y).mp e) (D.seed_transport g m)

lemma layer_cj (g : G) (p r i : ℕ) (x : V) :
    cj g (Layer Γ A p r x i) = Layer Γ A p r (g • x) i := by
  apply le_antisymm (D.layer_push _ _ _ _ _)
  have t := cj_mono g (D.layer_push g⁻¹ p r i (g • x))
  rwa [cj_cancel,inv_smul_smul] at t

lemma layer_norm (hi : i ≤ r) : Inside (stabilizer G x) (Layer Γ A p r x i) := by
  refine ⟨(D.layer_ball hi).trans ball_stab, fun g hg => mem_normalizer_iff_map_conj_eq.mpr ?_⟩
  exact (D.layer_cj g p r i x).trans (by rw [mem_stabilizer_iff.mp hg])

lemma layer_card [IsPretransitive G V] (x y : V) (p r i : ℕ) :
    Nat.card (Layer Γ A p r x i) = Nat.card (Layer Γ A p r y i) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [← D.layer_cj,card_cj]

end Data
end PSV
