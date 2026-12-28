module

public import PSV.Coprime

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

/-- Data for a single graph with finite stabilizers. No tree assumption. -/
structure Data (Γ : SimpleGraph V) (A : Subgroup G) (d : ℕ) : Prop where
  conn : Γ.Connected
  act : Preserves Γ G
  pair : LocalPair act A d
  fin : ∀ x : V, Finite (stabilizer G x)

abbrev DD (Γ : SimpleGraph V) (A : Subgroup G) (x y : V) (i : ℕ) :=
  ballKernel Γ A x i ⊓ ballKernel Γ A y i

lemma in_ball {a : G} : a ∈ ballKernel Γ A x i ↔
    a ∈ A ∧ ∀ z, Γ.dist x z ≤ i → a • z = z :=
  and_congr Iff.rfl (mem_fixingSubgroup_iff G)

lemma ball_stab : ballKernel Γ A x i ≤ stabilizer G x :=
  fun _ h => mem_stabilizer_iff.mpr ((in_ball.mp h).2 _ (by simp))

lemma ball_sub (h : i ≤ j) : ballKernel Γ A x j ≤ ballKernel Γ A x i :=
  fun _ m => in_ball.mpr ⟨m.1,fun v hv => (in_ball.mp m).2 v (hv.trans h)⟩

lemma ball_arc (e : Γ.Adj x y) : ballKernel Γ A x 1 ≤ arcGroup A x y :=
  fun _ h => ⟨h.1,ball_stab h, mem_stabilizer_iff.mpr
    ((in_ball.mp h).2 y (dist_eq_one_iff_adj.mpr e).le)⟩

lemma arc_comm (A : Subgroup G) (x y : V) : arcGroup A x y = arcGroup A y x := by
  unfold arcGroup
  rw [inf_comm (stabilizer G x)]

lemma dd_comm (Γ : SimpleGraph V) (A : Subgroup G) (x y : V) (i : ℕ) :
    DD Γ A x y i = DD Γ A y x i := inf_comm _ _

variable (D : Data Γ A d)
namespace Data
include D

lemma label (x : V) : Nonempty (Γ.neighborSet x ≃ Fin d) :=
  let ⟨e,_⟩ := D.pair x; ⟨e⟩

lemma star (x : V) : StarTransitiveAt Γ (⊤ : Subgroup G) x := by
  intro y z hy hz
  obtain ⟨e,h⟩ := D.pair x
  obtain ⟨b,hb,hb'⟩ := h.2.2.1 (e ⟨y,hy⟩) (e ⟨z,hz⟩)
  obtain ⟨a,_,rfl⟩ := Subgroup.mem_map.mp hb
  rw [starHom_apply] at hb'
  exact ⟨a.val, trivial,mem_stabilizer_iff.mp a.property,congrArg Subtype.val (e.injective hb')⟩

lemma star_in (x : V) {H : Subgroup G} (le : stabilizer G x ≤ H) :
    StarTransitiveAt Γ H x := by
  intro y z hy hz
  obtain ⟨a,_,ax,ay⟩ := D.star x _ _ hy hz
  exact ⟨a,le (mem_stabilizer_iff.mpr ax),ax,ay⟩

lemma arc_move [IsPretransitive G V] (e : Γ.Adj x y) (f : Γ.Adj u w) :
    ∃ t : G, t • x = u ∧ t • y = w := by
  obtain ⟨g,hg⟩ := exists_smul_eq G x u
  have eq := (D.act g _ _).mp e
  rw [hg] at eq
  obtain ⟨b,_,h,k⟩ := D.star u _ _ eq f
  exact ⟨b*g, by rw [mul_smul,hg,h], by rw [mul_smul,k]⟩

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

omit D in
lemma arc_norm {g : G} (hx : g • x = y) (hy : g • y = x) :
    g ∈ normalizer (arcGroup A x y : Set G) := by
  have stab (a : G) (v : V) :
      g * a * g⁻¹ ∈ stabilizer G (g • v) ↔ a ∈ stabilizer G v := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul]
    exact (MulAction.toPerm g).injective.eq_iff
  apply mem_normalizer_iff.mpr
  intro a
  have h : g*a*g⁻¹ ∈ arcGroup A (g • x) (g • y) ↔ a ∈ arcGroup A x y :=
    and_congr (mem_normalizer_iff.mp (show g ∈ normalizer (A : Set G) from
      by rw [A.normalizer_eq_top]; trivial) a).symm (and_congr (stab a x) (stab a y))
  rwa [hx,hy,arc_comm A y x,iff_comm] at h

end Data
end PSV
