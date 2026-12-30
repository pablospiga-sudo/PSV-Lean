module
public import GS.Prime
public import GS.Radius
public import PSV.Seed

/-! The last edge kernel supplies a central element of order p. Either
endpoint can supply the exact depth. No reversal of the edge is used. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

def EdgeP (Γ : SimpleGraph V) (A : Subgroup G) (p : ℕ) : Prop :=
  ∀ ⦃x y⦄, Γ.Adj x y → IsPGroup p (DD Γ A x y 2)

def Seed (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x y : V) : Set G :=
  {a | a ∈ DD Γ A x y r ∧ a ∈ centralizer (DD Γ A x y 2 : Set G) ∧ a^p = 1}

def seedGroup (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x y : V) (pos : 2 ≤ r) :
    Subgroup G where
  carrier := Seed Γ A p r x y
  one_mem' := ⟨one_mem _,one_mem _,one_pow _⟩
  mul_mem' {a b} h k := by
    have c : Commute a b := mem_centralizer_iff.mp k.2.1 a (dd_sub pos h.1)
    exact ⟨mul_mem h.1 k.1,mul_mem h.2.1 k.2.1,by rw [c.mul_pow,h.2.2,k.2.2,one_mul]⟩
  inv_mem' h := ⟨inv_mem h.1,inv_mem h.2.1,by rw [inv_pow,h.2.2,inv_one]⟩


namespace Data
variable (D : Data Γ A d) [A.Normal]
include D

lemma seed_transport (g : G) {a : G} (m : a ∈ Seed Γ A p r x y) :
    g*a*g⁻¹ ∈ Seed Γ A p r (g • x) (g • y) := by
  refine ⟨(D.dd_conj g a x y r).mpr m.1,?_,?_⟩
  · rw [← D.dd_cj]
    exact cj_cent g _ (mem_map.mpr ⟨a,m.2.1,rfl⟩)
  change (MulAut.conj g a)^p = 1
  rw [← map_pow,m.2.2,map_one]


theorem common_prime [FaithfulSMul G V] (L : Last Γ A r) (pos : 2 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ EdgeP Γ A p := by
  obtain ⟨x,y,e⟩ := L.edge
  obtain ⟨p,hp,b,t⟩ := D.edge_prime e (ne_by_le (L.live e) (dd_sub pos))
  refine ⟨p,hp,b,?_⟩
  intro u w f
  obtain ⟨g,j⟩ := D.dd_move e f 2
  rw [← j]
  exact t.map _

theorem seed_depth [Fact p.Prime] (L : Last Γ A r) (pos : 2 ≤ r)
    (P : EdgeP Γ A p) (e : Γ.Adj x y) :
    ∃ a ∈ Seed Γ A p r x y, a ≠ 1 ∧ (Depth Γ A x r a ∨ Depth Γ A y r a) := by
  let _ := D.finite_ball x 2
  let _ := finSub (show DD Γ A x y 2 ≤ ballKernel Γ A x 2 from inf_le_left)
  have n : Inside (DD Γ A x y 2) (DD Γ A x y r) := by
    refine ⟨dd_sub pos,fun g hg => D.dd_norm (.inl ⟨?_,?_⟩) _⟩
    · exact mem_stabilizer_iff.mp (ball_stab hg.1)
    exact mem_stabilizer_iff.mp (ball_stab hg.2)
  obtain ⟨a,m,c,o⟩ := central_element (P e) n (L.live e)
  have s : a ∈ Seed Γ A p r x y := ⟨m,c,o ▸ pow_orderOf_eq_one a⟩

  have ne : a ≠ 1 := by
    intro eq
    rw [eq,orderOf_one] at o
    exact (Fact.out : p.Prime).ne_one o.symm
  refine ⟨a,s,ne,?_⟩
  by_cases k : a ∈ ballKernel Γ A x (r+1)
  · refine .inr ⟨m.2,fun b => ne ?_⟩
    have j : a ∈ DD Γ A x y (r+1) := ⟨k,b⟩
    rwa [L.dead e,mem_bot] at j
  exact .inl ⟨m.1,k⟩
end Data
lemma seed_symm {a : G} (h : a ∈ Seed Γ A p r x y) : a ∈ Seed Γ A p r y x := by
  unfold Seed
  rw [dd_comm Γ A y x r,dd_comm Γ A y x 2]
  exact h

end GS
