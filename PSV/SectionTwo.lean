module

public import PSV.Rank
public import PSV.Family

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

/-- The size of an actual conjugacy orbit, expressed by the class index used here. -/
theorem cl_is_class (H : Subgroup G) (a : G) :
    cl H a = Nat.card {b : G // ∃ g ∈ H, g*a*g⁻¹ = b} := by
  let _ := actOn H (Set.univ : Set G) (fun _ _ _ _ => trivial)
  let b : (Set.univ : Set G) := ⟨a,trivial⟩
  have e : (centralizer ({a} : Set G)).subgroupOf H = stabilizer H b := by
    ext z
    rw [mem_subgroupOf,mem_centralizer_singleton_iff,mem_stabilizer_iff,Subtype.ext_iff]
    change z.val * a = a * z.val ↔ z.val * a * z.val⁻¹ = a
    rw [mul_inv_eq_iff_eq_mul]
  change ((centralizer ({a} : Set G)).subgroupOf H).index = _
  rw [e,index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer H b)]
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.val.val,by
        obtain ⟨t,ht⟩ := z.property
        exact ⟨t.val,t.property,congrArg Subtype.val ht⟩⟩
      invFun := fun z => ⟨⟨z.val,trivial⟩,by
        obtain ⟨t,ht,k⟩ := z.property
        exact ⟨⟨t,ht⟩,Subtype.ext k⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def constant (d h : ℕ) := Nat.clog 2 (rateBase d h) + (Nat.clog 2 d + 1) * (2*(d-1))

lemma binary_cost (d h m : ℕ) :
    (d*m)^(2*(d-1)) ≤ 2^(constant d h * (1 + Nat.log 2 m)) := by
  have l := Nat.le_pow_clog (by decide : 1 < 2) d
  have k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul l k) _).trans
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold constant
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  rw [mul_right_comm _ (2*(d-1))]
  apply Nat.mul_le_mul_right
  rw [mul_add,mul_one,add_mul,one_mul]
  omega

namespace Data
variable (D : Data Γ A d)
include D

lemma class_cost {h : ℕ} (e : Γ.Adj x y) (ne : A.index ≠ 0) (le : A.index ≤ h) :
    Nat.card (stabilizer G x) ≤ h * d * (d-1).factorial^2 * Nat.card (DD Γ A x y 1) := by
  let _ := D.fin x
  let _ := D.finite_ball x 0
  let _ := D.finite_arc x y
  obtain ⟨l⟩ := D.label x
  obtain ⟨k⟩ := D.label y
  have arc : (arcGroup A x y).relIndex (ballKernel Γ A x 0) ≤ d := by
    rw [D.zero_ball,show arcGroup A x y = stabilizer G y ⊓ (A ⊓ stabilizer G x) from by
      unfold arcGroup; ac_rfl,inf_relIndex_right]
    exact (relIndex_le_of_le_right inf_le_right ri_ne).trans (D.subdegree e)
  apply restrict_bound (DD Γ A x y 1)
  · apply (triangle _ (arcGroup A x y) _).trans
    exact Nat.mul_le_mul ((triangle _ (ballKernel Γ A x 0) _).trans
      (Nat.mul_le_mul ((D.at_zero _ ne).trans le) arc))
      (edge_kernel_index D.conn D.act A e l k).2
  rw [inf_eq_left.mpr (inf_le_left.trans ball_stab)]

variable [A.Normal] [IsPretransitive G V] [FaithfulSMul G V] {h : ℕ}

/-- Lemma 2.2 with one common integer constant. Using floor(log₂ m) strengthens part (ii). -/
theorem lemma_2_2 (L : Last Γ A r) (pos : 1 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) :
    (∀ j ≤ r, Nat.card (ballKernel Γ A x j) ≤ 2^(constant d h * (r+1-j))) ∧
    ∀ m : ℕ, 1 ≤ m →
      let T := Subgroup.closure {a : G | a ∈ ballKernel Γ A x 1 ∧ cl (stabilizer G x) a ≤ m}
      T ≤ ballKernel Γ A x (r - constant d h * (1 + Nat.log 2 m)) ∧
        Nat.card T ≤ 2^(constant d h * (1 + Nat.log 2 m)) := by
  constructor
  · intro j hj
    rw [pow_mul]
    exact (D.geometric L pos ne le x hj).trans (Nat.pow_le_pow_left
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)
  intro m hm T
  obtain ⟨deep,size⟩ := D.small_classes L x hm
  obtain ⟨y,e⟩ := D.near L x
  have a := binary_cost d h m
  have t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.pow_pos (Nat.mul_pos (D.dpos e) hm)))).trans a)
  exact ⟨deep.trans (ball_sub (by omega)),size.trans a⟩

/-- All the critical endpoint estimates hold for the same prime.
The quantification over pairs does not select a single orbit. -/
theorem critical_conclusion (L : Last Γ A r) (pos : 1 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ EdgeP Γ A p ∧
      (∀ u, ∃ x, Critical Γ A p r x u) ∧
      ∀ x u, Critical Γ A p r x u →
        2^(r+1) ≤ Nat.card (stabilizer G x) ∧ Nat.card (stabilizer G x) ≤
          d * (subdeg G x u * 2^(constant d h))^(2*(d-1)) := by
  obtain ⟨p,hp,pd,P⟩ := D.common_prime L pos
  let _ := Fact.mk hp
  refine ⟨p,hp,pd,P,D.critical_exists L pos P,fun x u c => ?_⟩
  obtain ⟨lo,b⟩ := D.critical_rate L pos ne le c
  exact ⟨lo,b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))) _))⟩

end Data
end PSV
