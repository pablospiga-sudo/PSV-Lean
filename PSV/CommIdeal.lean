module

public import PSV.Linear
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Operators
open Module
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]
  {ι : Type w} {A : ι → Subalgebra K R}

def Cross (A : ι → Subalgebra K R) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x⦄, x ∈ A i → ∀ ⦃y⦄, y ∈ A j → Commute x y

def terms (B : Subalgebra K R) : Set R :=
  {z | ∃ l ∈ B, ∃ a ∈ B, ∃ b ∈ B, ∃ r ∈ B, z = l * (a*b-b*a) * r}

def D (B : Subalgebra K R) := Submodule.span K (terms B)

variable {B : Subalgebra K R} {x y : R}

lemma D_mem (h : x ∈ D B) : x ∈ B := by
  suffices D B ≤ B.toSubmodule from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,a,ha,b,hb,r,hr,rfl⟩
  exact B.mul_mem (B.mul_mem hl (B.sub_mem (B.mul_mem ha hb) (B.mul_mem hb ha))) hr

lemma D_comm (h : x ∈ B) (k : y ∈ B) : x*y-y*x ∈ D B :=
  Submodule.subset_span ⟨1,B.one_mem,x,h,y,k,1,B.one_mem,by simp⟩

lemma D_left (h : x ∈ B) (k : y ∈ D B) : x*y ∈ D B := by
  induction k using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,a,ha,b,hb,r,hr,rfl⟩ := hz
    exact Submodule.subset_span ⟨x*l,B.mul_mem h hl,a,ha,b,hb,r,hr,by simp only [mul_assoc]⟩
  | zero => rw [mul_zero]; exact (D B).zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact (D B).add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact (D B).smul_mem _ hb

lemma D_right (h : x ∈ D B) (k : y ∈ B) : x*y ∈ D B := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,a,ha,b,hb,r,hr,rfl⟩ := hz
    exact Submodule.subset_span ⟨l,hl,a,ha,b,hb,r*y,B.mul_mem hr k,by simp only [mul_assoc]⟩
  | zero => rw [zero_mul]; exact (D B).zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact (D B).add_mem ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact (D B).smul_mem _ hb

lemma D_min {U : Submodule K R}
    (c : ∀ a ∈ B, ∀ b ∈ B, a*b-b*a ∈ U)
    (l : ∀ a ∈ B, ∀ b ∈ U, a*b ∈ U) (r : ∀ a ∈ U, ∀ b ∈ B, a*b ∈ U) : D B ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,a,ha,b,hb,j,hj,rfl⟩
  exact r _ (l _ hi _ (c _ ha _ hb)) _ hj

lemma strip {z : R} (h : z ∈ D B)
    (p : ∀ a ∈ B, Commute x a) (q : ∀ a ∈ B, Commute y a)
    (n : x*z*y ≠ 0) : ∃ a ∈ B, ∃ b ∈ B, x*(a*b-b*a)*y ≠ 0 := by
  by_contra! no
  apply n
  clear n
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,a,ha,b,hb,r,hr,rfl⟩ := hz
    calc
      _ = l * (x*(a*b-b*a)*y) * r := by
        simp only [mul_assoc, (p _ hl).left_comm, (q _ hr).eq]
      _ = 0 := by rw [no a ha b hb, mul_zero, zero_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb,add_zero]
  | smul a b _ hb => rw [mul_smul_comm,smul_mul_assoc,hb,smul_zero]

lemma vanish_iff (E F G : Submodule K R) : E * F * G = ⊥ ↔
    ∀ x ∈ E, ∀ y ∈ F, ∀ z ∈ G, x*y*z = 0 := by
  constructor
  · intro h x hx y hy z hz
    have e := Submodule.mul_mem_mul (Submodule.mul_mem_mul hx hy) hz
    rwa [h,Submodule.mem_bot] at e
  · intro h
    apply eq_bot_iff.mpr
    refine Submodule.mul_le.mpr fun t ht z hz => ?_
    rw [Submodule.mem_bot]
    exact Submodule.mul_induction_on ht (fun x hx y hy => h x hx y hy z hz)
      (fun a b ha hb => by rw [add_mul,ha,hb,add_zero])

def Vanish (A : ι → Subalgebra K R) : Prop :=
  ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → D (A i) * D (A j) * D (A k) = ⊥

end Operators
end
end PSV

