module

public import PSV.Balls
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}

lemma Inside.conj (n : Inside E K) (g : G) : Inside (cj g E) (cj g K) := by
  refine ⟨cj_mono _ n.1, ?_⟩
  have t := cj_mono g n.2
  rwa [show cj g (normalizer (K : Set G)) = normalizer (cj g K : Set G)
    from map_normalizer_eq_of_bijective K (MulAut.conj g).bijective] at t

lemma ng_exists (h : ¬ H ≤ K) : ∃ a : G, a ∈ H ∧ a ∉ K := by
  by_contra! h'
  exact h (fun _ m => h' _ m)
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

namespace Data
variable (D : Data Γ A d)
include D

lemma star_ne {s : G} (hs : s ∈ arcGroup A x y) (hn : s ∉ ballKernel Γ A x 1)
    (e : Γ.neighborSet x ≃ Fin d) :
    starHom D.act x e ⟨s,hs.2.1⟩ ≠ 1 := by
  intro triv
  apply hn
  refine in_ball.mpr ⟨hs.1,?_⟩
  intro w hw
  by_cases zero : Γ.dist x w = 0
  · rw [← D.conn.dist_eq_zero_iff.mp zero]
    exact mem_stabilizer_iff.mp hs.2.1
  have h := starHom_apply D.act x e ⟨s, hs.2.1⟩ ⟨w, dist_eq_one_iff_adj.mp (by omega)⟩
  rw [triv,Equiv.Perm.one_apply] at h
  exact congrArg Subtype.val (e.injective h.symm)

variable [A.Normal] [FaithfulSMul G V] [IsPretransitive G V]

lemma rad_moves (e : Γ.Adj x y) (ne : radical p (arcGroup A x y) ≠ ⊥) :
    ¬ radical p (arcGroup A x y) ≤ ballKernel Γ A x 1 := by
  intro h
  obtain ⟨b,bx,by'⟩ := D.arc_move e e.symm
  have fixed := cj_id (rad_char p _ (arc_norm (A := A) bx by'))
  have h' := cj_mono b h
  rw [fixed,D.ball_cj,bx] at h'
  have k' := D.kernel_in e.symm
  rw [arc_comm A y x] at k'
  exact ne (D.stop e _ (rad_inside p _).1
    (by rw [rad_eq (D.kernel_in e) h]; exact (D.ball_norm _ _).trans (rad_char _ _))
    (by rw [rad_eq k' h']; exact (D.ball_norm _ _).trans (rad_char _ _)))

lemma rad_prime_bound (e : Γ.Adj x y) [Fact p.Prime]
    (ne : radical p (arcGroup A x y) ≠ ⊥) : p ≤ d := by
  obtain ⟨s,hs,ns⟩ := ng_exists (D.rad_moves e ne)
  have he := (rad_inside p _).1 hs
  obtain ⟨l⟩ := D.label x
  let k : stabilizer G x := ⟨s,he.2.1⟩
  let f := starHom D.act x l
  obtain ⟨n,hn⟩ := rad_p p (arcGroup A x y) (⟨s,hs⟩ : radical p (arcGroup A x y))
  have pow : k ^ (p ^ n) = 1 := Subtype.ext (congrArg (fun z : radical p (arcGroup A x y) => z.val) hn)
  have dvd : orderOf (f k) ∣ p ^ n := orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,pow,map_one])
  have hp : p.Prime := Fact.out
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp dvd
  have jn : j ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hj
    exact D.star_ne he ns l (orderOf_eq_one_iff.mp hj)
  have a : orderOf (f k) ∣ d.factorial := by
    have h := orderOf_dvd_natCard (f k)
    rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  exact hp.dvd_factorial.mp (dvd_trans (by rw [hj]; exact dvd_pow_self p jn) a)

lemma coprime_star (e : Γ.Adj x y) [Fact p.Prime] [Fact q.Prime] (diff : p ≠ q)
    (ne : radical p (arcGroup A x y) ≠ ⊥)
    (t : H ≤ ballKernel Γ A x 1) (qt : IsPGroup q H) :
    StarTransitiveAt Γ (normalizer (H : Set G)) x := by
  let K := ballKernel Γ A x 1
  let S := radical p (arcGroup A x y)
  obtain ⟨s,hs,ns⟩ := ng_exists (D.rad_moves e ne)
  have he := (rad_inside p _).1 hs
  obtain ⟨l,rel⟩ := D.pair x
  let k : stabilizer G x := ⟨s,he.2.1⟩
  have mem : starHom D.act x l k ∈ (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) :=
    Subgroup.mem_map.mpr ⟨k, he.1, rfl⟩
  have fix : starHom D.act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext (mem_stabilizer_iff.mp he.2.2))
  obtain ⟨B,_,conjs,trans⟩ := lift_list D.act l rel k mem (D.star_ne he ns l) fix
  let U := stabilizer G x ⊓ centralizer (H : Set G)
  have inc : (B : Set G) ⊆ (↑(U ⊔ K) : Set G) := by
    intro b hb
    obtain ⟨g, rfl⟩ := conjs b hb
    have kg := (D.kernel_in e).conj g.val
    rw [cj_id (D.ball_norm x 1 g.property)] at kg
    have sg := (rad_inside p (arcGroup A x y)).conj g.val
    let _ := D.finite_arc x y
    let _ := finSub (rad_inside p (arcGroup A x y)).1
    let _ : Finite (cj g.val S) := Finite.of_surjective
      (fun a : S => (⟨_, Subgroup.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩ : cj g.val S))
      (by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩)
    have hgs : g.val * s * g.val⁻¹ ∈ cj g.val S := Subgroup.mem_map.mpr ⟨s,hs,rfl⟩
    obtain ⟨a,ha,ak,ac⟩ := correct diff kg sg ((rad_p _ _).map _) t qt hgs
    have sub : cj g.val (arcGroup A x y) ≤ stabilizer G x := by
      have l' : arcGroup A x y ≤ stabilizer G x := fun _ h => h.2.1
      exact (cj_mono _ l').trans_eq (cj_id ((stabilizer G x).le_normalizer g.property))
    have au : a ∈ U := ⟨sub (sg.1 ha),ac⟩
    have one : a ∈ U ⊔ K := (show U ≤ U ⊔ K from le_sup_left) au
    have two : a * (g.val * s * g.val⁻¹)⁻¹ ∈ U ⊔ K := (show K ≤ U ⊔ K from le_sup_right) ak
    change g.val * s * g.val⁻¹ ∈ U ⊔ K
    simpa only [inv_mul_cancel_left, inv_inv] using inv_mem (mul_mem (inv_mem one) two)
  intro v w hv hw
  obtain ⟨a,ha,_,aw⟩ := trans _ inc _ _ hv hw
  have h : a ∈ (↑(U ⊔ K) : Set G) := ha
  rw [coe_mul_of_left_le_normalizer_right U K (inf_le_left.trans (D.ball_norm _ _))] at h
  obtain ⟨b,hb,c,hc,rfl⟩ := h
  refine ⟨b,centralizer_le_normalizer _ hb.2, mem_stabilizer_iff.mp hb.1,?_⟩
  rwa [mul_smul,(in_ball.mp hc).2 v (dist_eq_one_iff_adj.mpr hv).le] at aw

/-- Lemma 2.1 including the prime bound and the finite edge index. -/
theorem edge_prime (e : Γ.Adj x y) (live : DD Γ A x y 1 ≠ ⊥) :
    (∃ p : ℕ, p.Prime ∧ p ≤ d ∧ IsPGroup p (DD Γ A x y 1)) ∧
    0 < (DD Γ A x y 1).relIndex (arcGroup A x y) ∧
    (DD Γ A x y 1).relIndex (arcGroup A x y) ≤ (d-1).factorial^2 := by
  obtain ⟨ex⟩ := D.label x
  obtain ⟨ey⟩ := D.label y
  refine ⟨?_, edge_kernel_index D.conn D.act A e ex ey⟩
  have k := D.kernel_in e
  have k' := D.kernel_in e.symm
  rw [arc_comm A y x] at k'
  have c := edge_centralizer D.conn D.pair e live
  have c' := edge_centralizer D.conn D.pair e.symm (by rw [inf_comm]; exact live)
  rw [arc_comm A y x] at c'
  let _ := D.finite_arc x y
  have sub : DD Γ A x y 1 ≤ arcGroup A x y := inf_le_left.trans k.1
  let _ := finSub sub
  obtain ⟨p,hp,ne⟩ := radical_exists (ne_by_le live sub) k k' c c'
    (D.ball_norm _ _) (D.ball_norm _ _) (D.stop e)
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,D.rad_prime_bound e ne,prime_reduction hp ?_⟩
  intro q hq diff T t qt
  let _ : Fact q.Prime := ⟨hq⟩
  have tx := D.coprime_star e diff.symm ne (t.trans inf_le_left) qt
  rw [arc_comm A x y] at ne
  have ty := D.coprime_star e.symm diff.symm ne (t.trans inf_le_right) qt
  exact propagation D.conn D.act e T ((t.trans sub).trans inf_le_right) tx ty

end Data
end PSV
