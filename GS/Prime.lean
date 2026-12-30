module
public import GS.Frattini

/-! The asymmetric Thompson–Wielandt step. A moving radical at x
controls the radius-two kernel at y. We use the coprime action on a
coset (PSV.correct) to correct each conjugate on the first star. -/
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

lemma star_ne {m : ℕ} {s : G} (hs : s ∈ arcGroup A x y) (hn : s ∉ ballKernel Γ A x 1)
    (e : Γ.neighborSet x ≃ Fin m) :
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


variable [A.Normal] [FaithfulSMul G V]

theorem centralizer_in (e : Γ.Adj x y) (live : DD Γ A x y 2 ≠ ⊥) :
    arcGroup A x y ⊓ centralizer (ballKernel Γ A x 1 : Set G) ≤ ballKernel Γ A x 1 := by
  intro s ha
  by_contra ns
  obtain ⟨_,_,l,rel⟩ := D.pair x
  let k : stabilizer G x := ⟨s,ha.1.2.1⟩
  have mem : starHom D.act x l k ∈ (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) :=
    Subgroup.mem_map.mpr ⟨k,ha.1.1,rfl⟩
  have fix : starHom D.act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext (mem_stabilizer_iff.mp ha.1.2.2))
  have ne := D.star_ne ha.1 ns l
  obtain ⟨B,_,conjs,trans⟩ := lift_list D.act l (rel.dichotomy.resolve_right
    (fun f => ne (f _ mem _ fix))) k mem ne fix
  let T := ballKernel Γ A y 2
  have le : T ≤ ballKernel Γ A x 1 :=
    D.ball_le (by rw [dist_eq_one_iff_adj.mpr e.symm])
  have incl : T ≤ stabilizer G x ⊓ stabilizer G y := le_inf (le.trans ball_stab) ball_stab
  have tx : StarTransitiveAt Γ (normalizer (T : Set G)) x := by
    apply trans
    intro b hb
    obtain ⟨g,rfl⟩ := conjs b hb
    apply centralizer_le_normalizer
    apply centralizer_le (show (T : Set G) ⊆ (ballKernel Γ A x 1 : Set G) from le)
    have r := cj_cent g.val (ballKernel Γ A x 1)
    rw [cj_id (D.ball_norm _ _ g.property)] at r
    exact r (Subgroup.mem_map.mpr ⟨s,ha.2,rfl⟩)
  have z := propagation D.conn D.act e T incl tx (D.star_in _ (D.ball_norm _ _))
  exact live (eq_bot_iff.mpr (inf_le_right.trans z.le))

omit [FaithfulSMul G V] [A.Normal] in
lemma rad_prime_bound (_e : Γ.Adj x y) [Fact p.Prime]
    (ne : ¬ radical p (arcGroup A x y) ≤ ballKernel Γ A x 1) : p ≤ d := by
  obtain ⟨s,hs,ns⟩ := ng_exists ne
  have he := (rad_inside p _).1 hs
  obtain ⟨j',le,⟨l⟩⟩ := D.label x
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
  have a : orderOf (f k) ∣ j'.factorial := by
    have h := orderOf_dvd_natCard (f k)
    rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  exact le_trans (hp.dvd_factorial.mp (dvd_trans (by rw [hj]; exact dvd_pow_self p jn) a)) le

omit [FaithfulSMul G V] in
lemma coprime_star (e : Γ.Adj x y) [Fact p.Prime] [Fact q.Prime] (diff : p ≠ q)
    (ne : ¬ radical p (arcGroup A x y) ≤ ballKernel Γ A x 1)
    (t : H ≤ ballKernel Γ A x 1) (qt : IsPGroup q H) :
    StarTransitiveAt Γ (normalizer (H : Set G)) x := by
  let K := ballKernel Γ A x 1
  let S := radical p (arcGroup A x y)
  obtain ⟨s,hs,ns⟩ := ng_exists ne
  have he := (rad_inside p _).1 hs
  obtain ⟨_,_,l,rel⟩ := D.pair x
  let k : stabilizer G x := ⟨s,he.2.1⟩
  have mem : starHom D.act x l k ∈ (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) :=
    Subgroup.mem_map.mpr ⟨k, he.1, rfl⟩
  have fix : starHom D.act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext (mem_stabilizer_iff.mp he.2.2))
  obtain ⟨B,_,conjs,trans⟩ := lift_list D.act l (rel.dichotomy.resolve_right
    (fun f => D.star_ne he ns l (f _ mem _ fix))) k mem (D.star_ne he ns l) fix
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


lemma opposite_prime (e : Γ.Adj x y) [Fact p.Prime]
    (ne : ¬ radical p (arcGroup A x y) ≤ ballKernel Γ A x 1) :
    IsPGroup p (ballKernel Γ A y 2) := by
  have hp : p.Prime := Fact.out
  let _ := D.finite_ball y 2
  apply (isPGroup_iff_primeFactors_card_subset hp.ne_zero).mpr
  intro q hq
  have prim := Nat.prime_of_mem_primeFactors hq
  by_cases eq : q = p
  · subst q
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩
  let _ : Fact q.Prime := ⟨prim⟩
  obtain ⟨T,t,f,m,ty⟩ := D.frattini_star y (q := q) (Nat.dvd_of_mem_primeFactors hq)
  have k : T ≤ ballKernel Γ A x 1 := t.trans (D.ball_le (by
    rw [dist_eq_one_iff_adj.mpr e.symm]))
  have tx := D.coprime_star e (Ne.symm eq) ne k f
  exact (m (propagation D.conn D.act e T
    (le_inf (k.trans ball_stab) (t.trans ball_stab)) tx ty)).elim

theorem edge_prime (e : Γ.Adj x y) (live : DD Γ A x y 2 ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ IsPGroup p (DD Γ A x y 2) := by
  have k := D.kernel_in e
  have k' := D.kernel_in e.symm
  rw [arc_comm A y x] at k'
  have c := D.centralizer_in e live
  have c' := D.centralizer_in e.symm (by rw [dd_comm]; exact live)
  rw [arc_comm A y x] at c'
  let _ := D.finite_arc x y
  have sub : DD Γ A x y 2 ≤ arcGroup A x y :=
    inf_le_left.trans ((ball_sub (by decide : 1 ≤ 2)).trans k.1)
  obtain ⟨p,hp,ne⟩ := radical_exists (ne_by_le live sub) k k' c c'
    (D.ball_norm _ _) (D.ball_norm _ _) (D.stop e)
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : radical p (arcGroup A x y) ≤ ballKernel Γ A x 1
  · have j : ¬ radical p (arcGroup A x y) ≤ ballKernel Γ A y 1 := by
      intro z
      exact ne (D.stop e _ (rad_inside p _).1
        (by rw [rad_eq k h]; exact (D.ball_norm _ _).trans (rad_char _ _))
        (by rw [rad_eq k' z]; exact (D.ball_norm _ _).trans (rad_char _ _)))
    rw [arc_comm A x y] at j
    exact ⟨p,hp,D.rad_prime_bound e.symm j,(D.opposite_prime e.symm j).to_le inf_le_left⟩
  exact ⟨p,hp,D.rad_prime_bound e h,(D.opposite_prime e h).to_le inf_le_right⟩
end Data
end GS
