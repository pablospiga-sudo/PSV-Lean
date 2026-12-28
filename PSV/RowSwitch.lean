module

public import PSV.RowOrder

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

open scoped Classical

/-- Only indices up to m are used. Row zero represents the top at the base. -/
def value (x : A.X m) (r : ℕ) (D : A.B) : L :=
  match r with
  | 0 => x.top
  | i+1 => if h : i < m then x.entry ⟨i,h⟩ D else 1

lemma value_pos (x : A.X m) (i : Fin m) (D : A.B) :
    A.value x (i.val+1) D = x.entry i D := dite_eq_left i.isLt

lemma value_mul (x y : A.X m) (r : ℕ) (D : A.B) :
    A.value (x*y) r D = A.value x r (A.pi y.top D) * A.value y r D := by
  cases r with
  | zero => rfl
  | succ i => by_cases h : i < m <;> simp [value,h,entry_mul]

lemma value_label (x : A.C m) (r : ℕ) (D : A.B) (p : r ≤ m) (q : r = 0 → D = A.base) :
    A.value x.val r D ∈ A.H ∧ A.pi (A.value x.val r D) = A.cocycle x.val.top D := by
  cases r with
  | zero => rw [q rfl];exact ⟨x.property,(A.cocycle_base x.property).symm⟩
  | succ i =>
    rw [value,dite_eq_left (show i < m from p)]
    exact ⟨x.val.fixes _ _,x.val.label _ _⟩

/-- The two matchings alternate. At the base the last row is unmatched. -/
def flip (m r : ℕ) (D : A.B) :=
  if D = A.base then
    (if r%2 = 0 then (if r < m then r+1 else r) else r-1)
  else if r%2 = 1 then r+1 else r-1

lemma flip_ok (e : m%2 = 0) (r : ℕ) (D : A.B) (p : r ≤ m) (q : r = 0 → D = A.base) :
    A.flip m r D ≤ m ∧ (A.flip m r D = 0 → D = A.base) := by
  unfold flip
  by_cases b : D = A.base
  · rw [ite_eq_left b];exact ⟨by split_ifs <;> omega,fun _ => b⟩
  rw [ite_eq_right b]
  have z : r ≠ 0 := fun h => b (q h)
  simp [b];split <;> omega

lemma flip_flip (e : m%2 = 0) (r : ℕ) (D : A.B) (p : r ≤ m) (q : r = 0 → D = A.base) :
    A.flip m (A.flip m r D) D = r := by
  unfold flip
  by_cases b : D = A.base
  · simp only [ite_eq_left b]; split_ifs <;> omega
  have z : r ≠ 0 := fun h => b (q h)
  simp only [ite_eq_right b]; split_ifs <;> omega

lemma flip_next (r : ℕ) (p : r < m) :
    ∃ D : A.B, (r = 0 → D = A.base) ∧ A.flip m r D = r+1 := by
  by_cases t : r%2 = 0
  · exact ⟨A.base,fun _ => rfl,by simp [flip,t,p]⟩
  obtain ⟨D,b⟩ := A.other
  exact ⟨D,fun h => by omega,by simp [flip,b,show r%2 = 1 by omega]⟩

lemma flip_move (y : A.C m) (r : ℕ) (D : A.B) :
    A.flip m r (A.pi y.val.top D) = A.flip m r D := by
  have h : A.pi y.val.top D = A.base ↔ D = A.base :=
    ⟨fun v => (A.pi y.val.top).injective (v.trans (A.H_pi y.property).symm),
      fun v => v.symm ▸ A.H_pi y.property⟩
  simp only [flip,h]

end Failure
end Converse
end
end PSV
