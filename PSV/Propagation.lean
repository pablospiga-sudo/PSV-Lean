module

public import PSV.CommonSwitch
public import PSV.PointCosets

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

def labels (m : ℕ) : Labelling (A.X m) L := ⟨A.projection m,A.onto m,A.x,A.tr⟩

lemma proper (m : ℕ) : ∃ a : A.X m, a ∉ A.C m := by
  obtain ⟨D,h⟩ := A.other
  obtain ⟨g,t⟩ := A.on_columns A.base D
  obtain ⟨a,e⟩ := A.onto m g
  exact ⟨a,fun u => h (t.symm.trans (A.H_pi (e ▸ (show A.projection m a ∈ A.H from u))))⟩

/-- Written before cancellation of the label of the conjugator.
The two sides are evaluations of (aya⁻¹)a = ay at the same source. -/
lemma conjugate_entry (a y : A.X m) (t : y.top = 1) (r : ℕ) (D : A.B) :
    A.value (a*y*a⁻¹) r (A.pi a.top D) * A.value a r D =
      A.value a r D * A.value y r D := by
  rw [← A.value_mul,inv_mul_cancel_right,A.value_mul,t,map_one];rfl

lemma propagate (R : Subgroup (A.X m)) (norm : R.Normal) (ker : ∀ y ∈ R, y.top = 1)
    (r : ℕ) (E : A.B) (h : ∀ y ∈ R, A.value y r E = 1) :
    ∀ D, ∀ y ∈ R, A.value y r D = 1 := by
  intro D y mY
  obtain ⟨g,t⟩ := A.on_columns D E
  obtain ⟨a,e⟩ := A.onto m g
  change a.top = g at e
  have v := A.conjugate_entry a y (ker y mY) r D
  rw [e,t,h _ (norm.conj_mem y mY a),one_mul] at v
  exact mul_left_cancel ((v.symm).trans (mul_one _).symm)

theorem rigidity (e : m%2 = 0) : Rigid (A.C m) (A.sigma e) := by
  intro R norm sub stable
  have ker : ∀ y ∈ R, y.top = 1 := by
    intro y h
    change y ∈ (A.labels m).proj.ker
    rw [← (A.labels m).core_eq]
    exact fun a => sub (norm.conj_mem y h a)
  have rows : ∀ r ≤ m, ∀ D, ∀ y ∈ R, A.value y r D = 1 := by
    intro r
    induction r with
    | zero => exact fun _ _ => ker
    | succ r ih =>
      intro p
      obtain ⟨E,q,t⟩ := A.flip_next r p
      apply A.propagate R norm ker _ E
      intro y h
      let z : A.C m := ⟨y,sub h⟩
      have u := ih (by omega) E (A.switch e z).val (stable z h)
      rw [A.value_switch e _ _ _ (by omega) q,t] at u
      exact u
  apply eq_bot_iff.mpr
  intro y h
  refine A.X_ext (ker y h) (fun i D => ?_)
  rw [← A.value_pos,rows _ i.isLt _ _ h];rfl

end Failure
end Converse
end
end PSV
