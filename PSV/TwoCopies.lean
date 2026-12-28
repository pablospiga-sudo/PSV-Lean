module

public import PSV.CosetParts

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

def reg : X →* Equiv.Perm (X × Bool) where
  toFun a :=
    { toFun := fun z => (a * z.1,z.2)
      invFun := fun z => (a⁻¹ * z.1,z.2)
      left_inv := fun _ => Prod.ext (inv_mul_cancel_left a _) rfl
      right_inv := fun _ => Prod.ext (mul_inv_cancel_left a _) rfl }
  map_one' := Equiv.Perm.ext (fun _ => Prod.ext (one_mul _) rfl)
  map_mul' a b := Equiv.Perm.ext (fun _ => Prod.ext (mul_assoc a b _) rfl)

lemma reg_injective : Function.Injective (reg (X := X)) := by
  intro a b h
  have v := congrArg (fun p : Equiv.Perm (X × Bool) => (p (1,false)).1) h
  exact mul_right_cancel (show a*1 = b*1 from v)

def swap (z : X × Bool) : X × Bool :=
  (front C σ z.1, if z.1 ∈ C then z.2 else !z.2)

lemma swap_twice (i : Function.Involutive σ) : Function.Involutive (swap C σ) := by
  rintro ⟨y,k⟩
  simp only [swap,front_twice C σ i y,front_mem]
  by_cases h : y ∈ C <;> simp [h]

variable (i : Function.Involutive σ)

def b := Function.Involutive.toPerm _ (swap_twice C σ i)

lemma b_sq : b C σ i * b C σ i = 1 := Equiv.Perm.ext (swap_twice C σ i)

lemma b_intertwines (c : C) : b C σ i * reg c.val = reg (σ c).val * b C σ i := by
  apply Equiv.Perm.ext
  rintro ⟨y,k⟩
  change swap C σ (c.val*y,k) =
    ((σ c).val * (swap C σ (y,k)).1,(swap C σ (y,k)).2)
  simp only [swap,front_mul,inside]

lemma b_conj (c : C) : b C σ i * reg c.val * b C σ i = reg (σ c).val := by
  rw [b_intertwines,mul_assoc,b_sq,mul_one]

lemma b_base : b C σ i (1,false) = (1,false) := by
  change swap C σ (1,false) = _
  simp [swap,front_one]

lemma changes {a : X} (h : a ∉ C) : (b C σ i (a,false)).2 = true := by
  change (swap C σ (a,false)).2 = _
  simp [swap,h]

lemma outside (h : ∃ a : X, a ∉ C) : b C σ i ∉ reg.range := by
  obtain ⟨a,u⟩ := h
  rintro ⟨k,e⟩
  have v := changes C σ i u
  rw [← e] at v
  exact Bool.false_ne_true v

lemma back (a : X) (h : b C σ i * reg a * b C σ i ∈ reg.range) : a ∈ C := by
  by_contra v
  obtain ⟨k,e⟩ := h
  have t := congrArg (fun p : Equiv.Perm (X × Bool) => (p (1,false)).2) e
  change false = (b C σ i (reg a (b C σ i (1,false)))).2 at t
  rw [b_base,show reg a (1,false) = (a,false) from Prod.ext (mul_one _) rfl,changes C σ i v] at t
  exact Bool.false_ne_true t

end Copies
end Converse
end
end PSV
