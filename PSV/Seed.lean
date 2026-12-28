module

public import PSV.Radius

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

lemma pg_sub (pg : IsPGroup p E) (le : H ≤ E) : IsPGroup p H :=
  pg.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

theorem central_element [Fact p.Prime] [Finite E] (pg : IsPGroup p E)
    (n : Inside E K) (live : K ≠ ⊥) :
    ∃ a : G, a ∈ K ∧ a ∈ centralizer (E : Set G) ∧ orderOf a = p := by
  let _ := finSub n.1
  have inv : ∀ t ∈ E, ∀ b ∈ (K : Set G), t * b * t⁻¹ ∈ (K : Set G) :=
    fun _ ht b hb => (mem_normalizer_iff.mp (n.2 ht) b).mp hb
  let _ := actOn E (K : Set G) inv
  have fix : (1 : K) ∈ fixedPoints E (K : Set G) := by
    apply mem_fixedPoints.mpr
    intro g
    exact Subtype.ext (show g.val * 1 * g.val⁻¹ = 1 by simp)
  have dvd := (pg_sub pg n.1).card_eq_or_dvd.resolve_left (mt Subgroup.card_eq_one.mp live)
  obtain ⟨b,hb,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ dvd fix
  let Z := K ⊓ centralizer (E : Set G)
  have le : Z ≤ K := inf_le_left
  let _ := finSub le
  have nt : Z ≠ ⊥ := by
    intro e
    have m : b.val ∈ Z := ⟨b.property,fix_cent inv hb⟩
    rw [e,mem_bot] at m
    exact ne (Subtype.ext m.symm)
  obtain ⟨a,ma,ord⟩ := prime_element p
    ((pg_sub pg (le.trans n.1)).card_eq_or_dvd.resolve_left (mt Subgroup.card_eq_one.mp nt))
  exact ⟨a,ma.1,ma.2,ord⟩

def EdgeP (Γ : SimpleGraph V) (A : Subgroup G) (p : ℕ) : Prop :=
  ∀ ⦃x y⦄, Γ.Adj x y → IsPGroup p (DD Γ A x y 1)

def Seed (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x y : V) : Set G :=
  {a | a ∈ DD Γ A x y r ∧ a ∈ centralizer (DD Γ A x y 1 : Set G) ∧ a^p = 1}

lemma dd_sub (h : i ≤ j) : DD Γ A x y j ≤ DD Γ A x y i :=
  inf_le_inf (ball_sub h) (ball_sub h)

def seedGroup (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x y : V) (pos : 1 ≤ r) :
    Subgroup G where
  carrier := Seed Γ A p r x y
  one_mem' := ⟨one_mem _,one_mem _,one_pow _⟩
  mul_mem' {a b} h k := by
    have c : Commute a b := mem_centralizer_iff.mp k.2.1 a (dd_sub pos h.1)
    exact ⟨mul_mem h.1 k.1,mul_mem h.2.1 k.2.1,by rw [c.mul_pow,h.2.2,k.2.2,one_mul]⟩
  inv_mem' h := ⟨inv_mem h.1,inv_mem h.2.1,by rw [inv_pow,h.2.2,inv_one]⟩

namespace Data
variable (D : Data Γ A d)
include D

lemma seed_class {h : ℕ} (ne : A.index ≠ 0) (le : A.index ≤ h)
    (e : Γ.Adj x y) {a : G} (m : a ∈ Seed Γ A p r x y) :
    cl (stabilizer G x) a ≤ h * d * (d-1).factorial^2 := by
  let _ := D.fin x
  let _ := D.finite_ball x 0
  let _ := D.finite_arc x y
  obtain ⟨l⟩ := D.label x
  obtain ⟨k⟩ := D.label y
  have arc : (arcGroup A x y).relIndex (ballKernel Γ A x 0) ≤ d := by
    rw [D.zero_ball,show arcGroup A x y = stabilizer G y ⊓ (A ⊓ stabilizer G x) from by
      unfold arcGroup; ac_rfl,inf_relIndex_right]
    exact (relIndex_le_of_le_right inf_le_right ri_ne).trans (D.subdegree e)
  have sub : DD Γ A x y 1 ≤ centralizer ({a} : Set G) :=
    fun b hb => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp m.2.1 b hb)
  apply (relIndex_le_of_le_left sub ri_ne).trans
  apply (triangle _ (arcGroup A x y) _).trans
  exact Nat.mul_le_mul ((triangle _ (ballKernel Γ A x 0) _).trans
    (Nat.mul_le_mul ((D.at_zero _ ne).trans le) arc))
    (edge_kernel_index D.conn D.act A e l k).2

variable [A.Normal]

lemma seed_transport (g : G) {a : G} (m : a ∈ Seed Γ A p r x y) :
    g*a*g⁻¹ ∈ Seed Γ A p r (g • x) (g • y) := by
  refine ⟨(D.dd_conj g a x y r).mpr m.1,?_,?_⟩
  · rw [← D.dd_cj]
    exact cj_cent g _ (mem_map.mpr ⟨a,m.2.1,rfl⟩)
  change (MulAut.conj g a)^p = 1
  rw [← map_pow,m.2.2,map_one]

variable [IsPretransitive G V]

theorem common_prime [FaithfulSMul G V] (L : Last Γ A r) (pos : 1 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ EdgeP Γ A p := by
  obtain ⟨x,y,e⟩ := L.edge
  obtain ⟨p,hp,b,t⟩ := (D.edge_prime e (ne_by_le (L.live e) (dd_sub pos))).1
  refine ⟨p,hp,b,?_⟩
  intro u w f
  obtain ⟨g,rfl,rfl⟩ := D.arc_move e f
  rw [← D.dd_cj]
  exact t.map _

theorem seed_depth [Fact p.Prime] (L : Last Γ A r) (pos : 1 ≤ r)
    (P : EdgeP Γ A p) (e : Γ.Adj x y) :
    ∃ a ∈ Seed Γ A p r x y, Depth Γ A x r a := by
  let _ := D.finite_ball x 1
  let _ := finSub (show DD Γ A x y 1 ≤ ballKernel Γ A x 1 from inf_le_left)
  have n : Inside (DD Γ A x y 1) (DD Γ A x y r) := by
    refine ⟨dd_sub pos,fun g hg => D.dd_norm (.inl ⟨?_,?_⟩) _⟩
    · exact mem_stabilizer_iff.mp (ball_stab hg.1)
    exact mem_stabilizer_iff.mp (ball_stab hg.2)
  obtain ⟨a,m,c,o⟩ := central_element (P e) n (L.live e)
  have s : a ∈ Seed Γ A p r x y := ⟨m,c,o ▸ pow_orderOf_eq_one a⟩
  by_cases k : a ∈ ballKernel Γ A x (r+1)
  · obtain ⟨g,hg,kg⟩ := D.arc_move e e.symm
    have b := D.seed_transport g s
    rw [hg,kg] at b
    have t : g*a*g⁻¹ ∈ Seed Γ A p r x y := by
      unfold Seed at b ⊢
      rwa [dd_comm Γ A y x r,dd_comm Γ A y x 1] at b
    refine ⟨_,t,t.1.1,fun f => ?_⟩
    rw [← kg] at f
    have h : a ∈ DD Γ A x y (r+1) := ⟨k,(D.ball_conj _ _ _ _).mp f⟩
    rw [L.dead e,mem_bot] at h
    rw [h,orderOf_one] at o
    exact (Fact.out : p.Prime).ne_one o.symm
  exact ⟨a,s,m.1,k⟩

end Data
end PSV
