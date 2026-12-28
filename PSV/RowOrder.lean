module

public import PSV.SourceLabels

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

lemma trivial_label {x : A.X m} (h : x ∈ (A.projection m).ker) (i : Fin m) (D : A.B) :
    x.entry i D ∈ A.N := by
  refine ⟨x.fixes _ _,?_⟩
  change x.top = 1 at h
  change A.pi _ = 1
  rw [x.label,h,A.cocycle_one]

def kernelArray (m : ℕ) : (A.projection m).ker ≃ (Fin m → A.B → A.N) where
  toFun x i D := ⟨x.val.entry i D,A.trivial_label x.property i D⟩
  invFun f := ⟨⟨1,fun i D => (f i D).val,fun i D => (f i D).property.1,
    fun i D => (show A.pi (f i D).val = 1 from (f i D).property.2).trans (A.cocycle_one D).symm⟩,rfl⟩
  left_inv x := Subtype.ext (A.X_ext (show x.val.top = 1 from x.property).symm fun _ _ => rfl)
  right_inv _ := rfl

theorem kernel_card (m : ℕ) :
    Nat.card (A.projection m).ker = Nat.card A.N ^ (m * Nat.card A.B) := by
  rw [Nat.card_congr (A.kernelArray m),Nat.card_fun,Nat.card_fun,Nat.card_fin,
    ← pow_mul,Nat.mul_comm]

theorem common_card (m : ℕ) :
    Nat.card (A.C m) = Nat.card A.H * Nat.card A.N ^ (m * Nat.card A.B) := by
  have l : (A.projection m).ker ≤ A.C m := by
    intro x h
    change A.projection m x ∈ A.H
    rw [MonoidHom.mem_ker.mp h];exact one_mem _
  have t := relIndex_mul_card (A.projection m).ker (A.C m)
  rw [inf_eq_left.mpr l,relIndex_ker,A.kernel_card] at t
  unfold C at t
  rw [Subgroup.map_comap_eq_self_of_surjective (A.onto m)] at t
  exact t.symm

lemma common_large (c : ℕ) : c < Nat.card (A.C (2*(c+1))) := by
  let _ : Nonempty A.B := ⟨A.base⟩
  have b : 0 < Nat.card A.B := Nat.card_pos
  rw [A.common_card]
  apply Nat.lt_two_pow_self.trans_le
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.card_pos : 0 < Nat.card A.H))
  apply (Nat.pow_le_pow_left A.N_two c).trans
  exact Nat.pow_le_pow_right (by have := A.N_two;omega)
    (le_trans (by omega : c ≤ 2*(c+1)) (Nat.le_mul_of_pos_right _ b))

end Failure
end Converse
end
end PSV
