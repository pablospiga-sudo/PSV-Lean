module
public import GS.RowPropagation

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Converse
namespace Rows
variable {a b n : ℕ} {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))}
variable (A : Failure L) (α : Fin b)

open SemidirectProduct
variable (t : Transitive M)

lemma in_core {X : Type} [Group X] (P : Labelling X L)
    (R : Subgroup X) (r : R.Normal) (s : R ≤ P.edge) (x : X) (h : x ∈ R) :
    P.proj x = 1 := by
  change x ∈ P.proj.ker
  rw [← P.core_eq]
  exact fun g => s (r.conj_mem _ h g)

theorem faithful (hb : 2 ≤ b) (n : ℕ) :
    Amalgam.Faithful (first A α M n) (second A α t n) (across A α t n) := by
  intro R T r s u v w
  let I : A.X (n*b) →* X₀ A α M n := inl
  have k : ∀ x ∈ R.comap I, x.top = 1 :=
    fun x h => in_core (first A α M n) R r u (I x) h
  have z : R.comap I ≤ A.C (n*b) := fun x h => u (show I x ∈ R from h)
  have stab (x : A.C (n*b)) (h : x.val ∈ R.comap I) (g : M) :
      (pull A α g x).val ∈ R.comap I := by
    have e (y : A.C (n*b)) : y.val ∈ R.comap I ↔ (inl y : X₁ A α M n) ∈ T :=
      w ⟨I y.val,y.property⟩
    rw [e]
    have m := s.conj_mem _ ((e x).mp h) (inr g⁻¹)
    rw [← map_inv,← inl_aut] at m
    change inl (pull A α (g⁻¹)⁻¹ x) ∈ T at m
    rwa [inv_inv] at m
  have a := rigidRows A α t hb _ inferInstance k z stab
  apply eq_bot_iff.mpr
  intro x hx
  let i : (first A α M n).edge := ⟨x,u hx⟩
  have d : x.right.val = 1 :=
    in_core (second A α t n) T s v (across A α t n i).val ((w i).mp hx)
  have p : I x.left = x := SemidirectProduct.ext rfl (Subtype.ext d.symm)
  have q : x.left ∈ R.comap I := by rw [mem_comap,p];exact hx
  rw [a,mem_bot] at q
  rw [mem_bot,← p,q,map_one]

lemma large_edge (hb : 2 ≤ b) (c : ℕ) :
    c < Nat.card (first A α M (c+1)).edge := by
  let n := c+1
  let F (z : A.C (n*b)) : (first A α M n).edge := ⟨inl z.val,z.property⟩
  have u : Function.Injective F := by
    intro x y e
    exact Subtype.ext (congrArg (fun z : (first A α M n).edge => z.val.left) e)
  apply lt_of_lt_of_le _ (Nat.card_le_card_of_injective F u)
  let _ : Nonempty A.B := ⟨A.base⟩
  rw [A.common_card]
  apply Nat.lt_two_pow_self.trans_le
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.card_pos : 0 < Nat.card A.H))
  apply (Nat.pow_le_pow_left A.N_two c).trans
  exact Nat.pow_le_pow_right (by have := A.N_two;omega)
    (le_trans (Nat.le_succ c) (le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
      (Nat.le_mul_of_pos_right _ (Nat.card_pos : 0 < Nat.card A.B))))

include A t in
theorem unbounded (hb : 2 ≤ b) (c : ℕ) :
    ∃ k, c < k ∧ Amalgam.Witness L M k := by
  let β : Fin b := ⟨0,by omega⟩
  exact ⟨_,large_edge A β (M:=M) hb c,Amalgam.realise _ _ _ (faithful A β t hb (c+1))⟩

end Rows
end
end GS
