module
public import GS.RowExtensions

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

variable (t : Transitive M)

include t in
lemma connects (hb : 2 ≤ b) (K : Place n b → Prop) (start : K none)
    (step : ∀ r D, (r = none → D = A.base) → K r → ∀ g : M, K (move A α n g D r)) :
    ∀ r, K r := by
  obtain ⟨E,hE⟩ := A.other
  let β : Fin b := if α.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : β ≠ α := by unfold β;split <;> simp only [Ne,Fin.ext_iff] <;> omega
  obtain ⟨g,m,u⟩ := t α β
  have jump (r : Place n b) (hr : K r) (i : Fin n) (e : cycle α n r = some (i,α)) :
      ∀ j, K (some (i,j)) := by
    have q := step r A.base (fun _ => rfl) hr ⟨g,m⟩
    have v : (⟨g,m⟩ : M) • α = β := u
    rw [move,ite_eq_left rfl,e,plain,v,show (cycle α n).symm (some (i,β)) = some (i,β) from
      (Equiv.symm_apply_eq _).mpr (cycle_off α i β ne).symm] at q
    intro j
    obtain ⟨k,h,w⟩ := t β j
    have z := step (some (i,β)) E (by simp) q ⟨k,h⟩
    rw [move,ite_eq_right hE,plain,show (⟨k,h⟩ : M) • β = j from w] at z
    exact z
  have chain (i : ℕ) (p : i < n) : ∀ j, K (some (⟨i,p⟩,j)) := by
    induction i with
    | zero => exact jump none start _ (cycle_start α p)
    | succ i ih =>
      have l : i < n := by omega
      exact jump (some (⟨i,l⟩,α)) (ih l α) _ (cycle_next α ⟨i,l⟩ p)
  rintro (_|⟨i,j⟩)
  · exact start
  exact chain _ i.isLt j

include t in
theorem rigidRows (hb : 2 ≤ b) (R : Subgroup (A.X (n*b))) (norm : R.Normal)
    (ker : ∀ y ∈ R, y.top = 1) (sub : R ≤ A.C (n*b))
    (stable : ∀ x : A.C (n*b), x.val ∈ R → ∀ g : M, (pull A α g x).val ∈ R) :
    R = ⊥ := by
  let K (r : Place n b) := ∀ D, ∀ y ∈ R, cell A y r D = 1
  have start : K none := fun _ => ker
  have step (r : Place n b) (E : A.B) (v : r = none → E = A.base) (p : K r) (g : M) :
      K (move A α n g E r) := by
    have z (y : A.X (n*b)) (h : y ∈ R) : cell A y (move A α n g E r) E = 1 := by
      let x : A.C (n*b) := ⟨y,sub h⟩
      have u := p E _ (stable x h g)
      rw [read_pull A α g x r E v] at u
      exact u
    generalize e : move A α n g E r = w at z ⊢
    rcases w with _|ij
    · exact start
    let i := finProdFinEquiv ij
    have q := A.propagate R norm ker (i.val+1) E (by
      intro y h
      rw [A.value_pos]
      exact z y h)
    intro D y h
    have e' := q D y h
    rw [A.value_pos] at e'
    exact e'
  have all := connects A α t hb K start step
  apply eq_bot_iff.mpr
  intro y h
  refine A.X_ext (ker y h) (fun i D => ?_)
  obtain ⟨ij,rfl⟩ := finProdFinEquiv.surjective i
  exact all (some ij) D y h

end Rows
end
end GS
