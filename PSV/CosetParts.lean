module

public import PSV.PointCosets

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]
variable (C : Subgroup X) (σ : C ≃* C)
open scoped Classical

namespace Copies

def rep (z : X ⧸ C) : X :=
  if z = ↑(1:X) then 1 else (QuotientGroup.mk_surjective z).choose

lemma rep_spec (z : X ⧸ C) : (↑(rep C z) : X ⧸ C) = z := by
  unfold rep
  split
  · next h => exact h.symm
  exact (QuotientGroup.mk_surjective z).choose_spec

/-- Left actions require the decomposition y = c t. Invert representatives
of left cosets to obtain representatives of right cosets. -/
def tail (y : X) := (rep C ↑y⁻¹)⁻¹

lemma tail_one : tail C 1 = 1 := by simp [tail,rep]

def part (y : X) : C := ⟨y*(tail C y)⁻¹,by
  have v := QuotientGroup.eq.mp (rep_spec C ↑y⁻¹).symm
  rw [inv_inv] at v
  rwa [tail,inv_inv]⟩

lemma decomp (y : X) : (part C y).val * tail C y = y := inv_mul_cancel_right _ _

lemma inside (c : C) (y : X) : c.val*y ∈ C ↔ y ∈ C := by
  refine ⟨fun h => ?_,fun h => C.mul_mem c.property h⟩
  simpa only [inv_mul_cancel_left] using C.mul_mem (C.inv_mem c.property) h

lemma tail_mul (c : C) (y : X) : tail C (c.val*y) = tail C y := by
  have t : (↑((c.val*y)⁻¹) : X ⧸ C) = ↑y⁻¹ := by
    apply QuotientGroup.eq.mpr
    rw [inv_inv,mul_inv_cancel_right]
    exact c.property
  rw [tail,t];rfl

lemma part_mul (c : C) (y : X) : part C (c.val*y) = c * part C y := by
  apply Subtype.ext
  change c.val*y * (tail C (c.val*y))⁻¹ = c.val * (y*(tail C y)⁻¹)
  rw [tail_mul,mul_assoc]

lemma unique_parts (c : C) (y : X) (e : c.val * tail C y = y) : c = part C y :=
  Subtype.ext (mul_right_cancel (e.trans (decomp C y).symm))

def front (y : X) : X := (σ (part C y)).val * tail C y
def changePart (y : X) := σ (part C y) * (part C y)⁻¹

lemma front_eq (y : X) : front C σ y = (changePart C σ y).val * y := by
  change _ = (σ (part C y)).val * (y * (tail C y)⁻¹)⁻¹ * y
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_right];rfl

lemma front_mem (y : X) : front C σ y ∈ C ↔ y ∈ C := by
  rw [front_eq,inside]

lemma front_mul (c : C) (y : X) : front C σ (c.val*y) = (σ c).val * front C σ y := by
  rw [front,part_mul,map_mul,tail_mul,Subgroup.coe_mul,mul_assoc];rfl

lemma front_one : front C σ 1 = 1 := by
  have h : part C 1 = 1 := (unique_parts C 1 1 (by rw [tail_one,Subgroup.coe_one,one_mul])).symm
  rw [front,h,tail_one,map_one,Subgroup.coe_one,one_mul]

lemma front_twice (i : Function.Involutive σ) : Function.Involutive (front C σ) := by
  intro y
  have h : part C (front C σ y) = σ (part C y) := by
    rw [front_eq,part_mul,changePart,inv_mul_cancel_right]
  have t : tail C (front C σ y) = tail C y := by rw [front_eq,tail_mul]
  change (σ (part C (front C σ y))).val * tail C (front C σ y) = y
  rw [h,t,i _,decomp]

end Copies
end Converse
end
end PSV
