module

public import PSV.CommonSwitch

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
namespace Failure
variable (A : Failure L) {m : ℕ}

/-- The orbits of K and J coincide. -/
lemma kernel_orbits (u v : Fin d) :
    A.col u = A.col v ↔ ∃ k ∈ A.pi.ker, k.val v = u := by
  constructor
  · intro h
    obtain ⟨k,t,e⟩ := (A.same_col u v).mp h
    exact ⟨⟨k,A.sub t⟩,A.in_kernel _ t,e⟩
  rintro ⟨k,t,rfl⟩
  rw [← A.pi_col,MonoidHom.mem_ker.mp t];rfl

/-- Identify the block stabiliser as a subgroup of the full symmetric group. -/
lemma image_fixer : A.H.map A.pi = A.pi.range ⊓ stabilizer (Equiv.Perm A.B) A.base := by
  apply le_antisymm
  · rintro _ ⟨g,m,rfl⟩
    exact ⟨⟨g,rfl⟩,mem_stabilizer_iff.mpr (A.H_pi m)⟩
  rintro _ ⟨⟨g,rfl⟩,h⟩
  exact A.lift_fixer (mem_stabilizer_iff.mp h)

/-- Difference from one chosen lift identifies a single entry fibre with N.
This also checks the count at nonidentity labels. -/
lemma entry_count (g : L) (D : A.B) :
    Nat.card {a : L // a ∈ A.H ∧ A.pi a = A.cocycle g D} = Nat.card A.N := by
  obtain ⟨z,h,t⟩ := A.lift_label g D
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨a.val*z⁻¹,A.H.mul_mem a.property.1 (A.H.inv_mem h), by
      change A.pi (a.val*z⁻¹) = 1
      rw [map_mul,map_inv,t,a.property.2,mul_inv_cancel]⟩
    invFun := fun n => ⟨n.val*z,A.H.mul_mem n.property.1 h, by
      rw [map_mul,MonoidHom.mem_ker.mp n.property.2,one_mul,t]⟩
    left_inv := fun _ => Subtype.ext (inv_mul_cancel_right _ _)
    right_inv := fun _ => Subtype.ext (mul_inv_cancel_right _ _) }

lemma four_rows {D : A.B} (h : D ≠ A.base) :
    (List.range 5).map (fun r => A.flip 4 r A.base) = [1,0,3,2,4] ∧
    [1,2,3,4].map (fun r => A.flip 4 r D) = [2,1,4,3] := by
  simp only [flip,ite_eq_right h]
  exact ⟨rfl,rfl⟩

end Failure
end Converse
end
end PSV
