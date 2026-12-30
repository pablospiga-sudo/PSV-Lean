module
public import GS.Rank
public import PSV.Critical

/-! The starting and terminal vertices have specified types. The subdegree
is directed and does not have to be symmetric. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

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


variable [A.Normal]

theorem critical_exists [Fact p.Prime] (L : Last Γ A r) (pos : 2 ≤ r)
    (P : EdgeP Γ A p) : ∃ x u, Critical Γ A p r x u := by
  obtain ⟨u,y,a,e,m,t⟩ := D.deep_seed L pos P
  obtain ⟨v,_,l,_,_,_,ns⟩ := D.first_move t (by omega)
  exact ⟨v,u,dist_comm.trans l,fun b => ns (b (in_layer (by simp) e m))⟩

theorem critical_move (g : G) (C : Critical Γ A p r x u) :
    Critical Γ A p r (g • x) (g • u) := by
  refine ⟨(D.dist g _ _).trans C.1,?_⟩
  intro t
  apply C.2
  have b := cj_mono g⁻¹ t
  unfold Block at b
  rw [D.layer_cj,D.ball_cj,inv_smul_smul,inv_smul_smul] at b
  exact b

variable [FaithfulSMul G V]
omit [A.Normal] in
theorem local_order (br : Branch Γ) {a : G} (e : Γ.Adj x y) (m : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    Nat.card (stabilizer G y) ≤ (d * cl (stabilizer G x) a)^cost d := by
  let _ := D.fin x
  let _ := D.fin y
  have pos : 1 ≤ cl (stabilizer G x) a := Nat.pos_of_ne_zero ri_ne
  apply D.list_bound br e m ns le_rfl (Nat.mul_pos (D.dpos e) pos)
  intro g t gx ty
  have l : Γ.Adj y ((t*g) • x) := by
    rw [mul_smul,gx]
    exact ty ▸ (D.act t _ _).mp e.symm
  let _ := D.fin ((t*g) • x)
  apply (triangle _ (stabilizer G ((t*g) • x)) _).trans
  apply Nat.mul_le_mul (D.subdegree l)
  change cl (stabilizer G ((t*g) • x)) _ ≤ cl (stabilizer G x) a
  rw [← cj_stab,cl_cj]

theorem critical_rate (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r)
    {h : ℕ} (ne : A.index ≠ 0) (le : A.index ≤ h) (C : Critical Γ A p r x u) :
    2^(r+1) ≤ (d * (subdeg G x u * rateBase d h))^cost d := by
  obtain ⟨y,e,_,arc,a,m,ns⟩ := D.critical_mover C (by omega)
  let _ := D.fin y
  apply ((D.lower L y 0).trans (card_sub ball_stab)).trans
  apply (D.local_order br e (arc m) ns).trans
  have b := D.layer_upper br L pos ne le u p (Nat.zero_le r)
  rw [pow_one] at b
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    ((D.critical_class x m).trans (Nat.mul_le_mul_left _ b))) _

end Data
end GS
