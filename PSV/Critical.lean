module

public import PSV.Steps

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

lemma normal_class [Finite K] (n : H ≤ normalizer (K : Set G)) {a : G} (m : a ∈ K) :
    cl H a ≤ Nat.card K := by
  let _ := actOn H (K : Set G)
    (fun _ ht b hb => (mem_normalizer_iff.mp (n ht) b).mp hb)
  let b : K := ⟨a,m⟩
  have e : (centralizer ({a} : Set G)).subgroupOf H = stabilizer H b := by
    ext z
    rw [mem_subgroupOf,mem_centralizer_singleton_iff,mem_stabilizer_iff,Subtype.ext_iff]
    change z.val * a = a * z.val ↔ z.val * a * z.val⁻¹ = a
    rw [mul_inv_eq_iff_eq_mul]
  change ((centralizer ({a} : Set G)).subgroupOf H).index ≤ _
  rw [e,index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer H b)]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Endpoints of a critical geodesic. On the tree the geodesic is unique. -/
def Critical (Γ : SimpleGraph V) (A : Subgroup G) (p r : ℕ) (x u : V) : Prop :=
  Γ.dist x u = r ∧ ¬ Block Γ A p r u ≤ ballKernel Γ A x 1

namespace Data
variable (D : Data Γ A d)
include D

lemma critical_mover (C : Critical Γ A p r x u) (pos : 1 ≤ r) :
    ∃ y, Γ.Adj x y ∧ Γ.dist u y + 1 = r ∧ Block Γ A p r u ≤ arcGroup A x y ∧
      ∃ a ∈ Block Γ A p r u, a ∉ ballKernel Γ A x 1 := by
  have t : Γ.dist u x = r := dist_comm.trans C.1
  obtain ⟨y,e,k⟩ := D.pre (show u ≠ x by intro E; simp [E] at t; omega)
  refine ⟨y,e,k.trans t,?_,ng_exists C.2⟩
  intro a m
  have b := in_ball.mp (D.block_ball m)
  exact ⟨b.1,mem_stabilizer_iff.mpr (b.2 x t.le),mem_stabilizer_iff.mpr (b.2 y (by omega))⟩

lemma critical_class [A.Normal] (x : V) {a : G} (m : a ∈ Block Γ A p r u) :
    cl (stabilizer G x) a ≤ subdeg G x u * Nat.card (Block Γ A p r u) := by
  let _ := D.fin x
  let _ := D.layer_finite u (Nat.zero_le r) p
  let _ := finSub (show stabilizer G u ⊓ stabilizer G x ≤ stabilizer G x from inf_le_right)
  have n : stabilizer G u ⊓ stabilizer G x ≤ normalizer (Block Γ A p r u : Set G) :=
    inf_le_left.trans (D.layer_norm (Nat.zero_le r)).2
  apply (triangle _ (stabilizer G u ⊓ stabilizer G x) _).trans
  rw [inf_relIndex_right]
  exact Nat.mul_le_mul_left _ (normal_class n m)

variable [A.Normal] [IsPretransitive G V]

theorem critical_exists [Fact p.Prime] (L : Last Γ A r) (pos : 1 ≤ r) (P : EdgeP Γ A p)
    (u : V) : ∃ x, Critical Γ A p r x u := by
  obtain ⟨a,m,t⟩ := D.layer_depth L pos P u (Nat.zero_le r)
  obtain ⟨v,_,l,_,_,_,ns⟩ := D.first_move t pos
  exact ⟨v,dist_comm.trans l,fun b => ns (b m)⟩

variable [FaithfulSMul G V]

omit [A.Normal] in
theorem local_order {a : G} (e : Γ.Adj x y) (m : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    Nat.card (stabilizer G x) ≤ d * (cl (stabilizer G x) a)^(2*(d-1)) := by
  let _ := D.fin x
  let _ := finSub (show stabilizer G y ⊓ stabilizer G x ≤ stabilizer G x from inf_le_right)
  apply restrict_bound (stabilizer G y) (D.subdegree e)
  apply D.list_bound e m ns (inf_comm _ _).le (Nat.pos_of_ne_zero ri_ne)
  intro g hg
  have sub : stabilizer G y ⊓ stabilizer G x ≤ stabilizer G (g • x) := by
    rcases hg with k|k <;> rw [k]
    · exact inf_le_right
    exact inf_le_left
  let _ := D.fin (g • x)
  change cl _ _ ≤ cl (stabilizer G x) a
  rw [← cl_cj g a, cj_stab]
  exact relIndex_le_of_le_right sub ri_ne

theorem critical_rate (L : Last Γ A r) (pos : 1 ≤ r)
    {h : ℕ} (ne : A.index ≠ 0) (le : A.index ≤ h) (C : Critical Γ A p r x u) :
    2^(r+1) ≤ Nat.card (stabilizer G x) ∧ Nat.card (stabilizer G x) ≤
      d * (subdeg G x u * rateBase d h)^(2*(d-1)) := by
  let _ := D.fin x
  obtain ⟨y,e,_,arc,a,m,ns⟩ := D.critical_mover C pos
  refine ⟨(D.lower L x 0).trans (card_sub ball_stab), (D.local_order e (arc m) ns).trans ?_⟩
  have b := D.layer_upper L pos ne le u p (Nat.zero_le r)
  rw [pow_one] at b
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((D.critical_class x m).trans (Nat.mul_le_mul_left _ b)) _)

end Data
end PSV
