module
public import GS.Base
public import GS.Layers

/-! Uniform geometric upper bound for both types, including the type
where an element of exact depth r may not be available. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

def massBase (d h : ℕ) := radiusBound d h 3
def rateBase (d h : ℕ) := d * (d^2 * massBase d h)^cost d

namespace Data
variable (D : Data Γ A d)
include D

lemma seed_class {h : ℕ} (ne : A.index ≠ 0) (le : A.index ≤ h)
    (e : Γ.Adj x y) {a : G} (m : a ∈ Seed Γ A p r x y) :
    cl (stabilizer G x) a ≤ massBase d h := by
  let _ := D.fin x
  have sub : DD Γ A x y 2 ≤ centralizer ({a} : Set G) :=
    fun b hb => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp m.2.1 b hb)
  exact (relIndex_le_of_le_left sub ri_ne).trans (D.fixed_edge ne le e 2)

variable [A.Normal] [FaithfulSMul G V] {h : ℕ}

theorem mass (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r)
    (ne : A.index ≠ 0) (le : A.index ≤ h) (x : V) (j : ℕ) :
    Nat.card (ballKernel Γ A x j) ≤ d * (d^(r+2-j) * massBase d h)^cost d := by
  obtain ⟨q,hq,_,P⟩ := D.common_prime L pos
  let _ := Fact.mk hq
  obtain ⟨y,e⟩ := D.near L x
  obtain ⟨a,m,_,t⟩ := D.seed_depth L pos P e
  let _ := D.fin x
  have one : 1 ≤ massBase d h :=
    le_trans (Nat.pos_of_ne_zero ri_ne) (D.seed_class ne le e m)
  rcases t with t|t
  · exact D.mass_at br one (D.seed_class ne le e m) t (by omega) j x
  exact D.mass_at br one (D.seed_class ne le e.symm (seed_symm m)) t (by omega) j x

theorem geometric (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r)
    (ne : A.index ≠ 0) (le : A.index ≤ h) (x : V) (hj : j ≤ r) :
    Nat.card (ballKernel Γ A x j) ≤ rateBase d h ^ (r+1-j) := by
  obtain ⟨y,e⟩ := D.near L x
  apply (D.mass br L pos ne le x j).trans
  unfold rateBase
  rw [mul_pow d _ (r+1-j),← pow_mul, mul_comm (cost d),pow_mul _ (r+1-j) (cost d),
    mul_pow (d^2) (massBase d h) (r+1-j),← pow_mul]
  exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_right (D.dpos e) (by omega))
      (Nat.le_self_pow (by omega) _)) _)

theorem layer_upper (br : Branch Γ) (L : Last Γ A r) (pos : 2 ≤ r) (ne : A.index ≠ 0) (le : A.index ≤ h)
    (x : V) (p : ℕ) (hi : i ≤ r) :
    Nat.card (Layer Γ A p r x i) ≤ rateBase d h ^ (i+1) := by
  let _ := D.finite_ball x (r-i)
  apply (card_sub (D.layer_ball hi)).trans
  simpa only [show r+1-(r-i) = i+1 by omega] using
    D.geometric br L pos ne le x (show r-i ≤ r by omega)

end Data
end GS
