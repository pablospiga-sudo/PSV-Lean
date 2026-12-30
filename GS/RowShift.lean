module
public import PSV.SectionTwelve
public import Mathlib.GroupTheory.SemidirectProduct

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
abbrev Place (n b : ℕ) := Option (Fin n × Fin b)

/-- The extra place is the top entry at the base column. Cycle that place
through the distinguished points of all n copies of the second action. -/
def bump (n : ℕ) : Place n b → Place n b
  | none => if h : 0 < n then some (⟨0,h⟩,α) else none
  | some (i,j) => if j = α then
      (if h : i.val + 1 < n then some (⟨i.val+1,h⟩,α) else none) else some (i,j)

lemma bump_inj (n : ℕ) : Function.Injective (bump α n) := by
  rintro (_|⟨i,j⟩) (_|⟨k,l⟩) h
  · rfl
  all_goals
    simp only [bump] at h
    split_ifs at h <;> simp only [Option.some.injEq,Prod.mk.injEq,Fin.ext_iff] at h
    all_goals first | simp only [Option.some.injEq,Prod.mk.injEq];omega | omega

def cycle (n : ℕ) : Equiv.Perm (Place n b) :=
  Equiv.ofBijective _ (⟨bump_inj α n,Finite.surjective_of_injective (bump_inj α n)⟩)

lemma cycle_off (i : Fin n) (j : Fin b) (h : j ≠ α) : cycle α n (some (i,j)) = some (i,j) := by
  change bump α n (some (i,j)) = _
  rw [bump,ite_eq_right h]
lemma cycle_start (p : 0 < n) : cycle α n none = some (⟨0,p⟩,α) := by
  change bump α n none = _
  rw [bump,dite_eq_left p]
lemma cycle_next (i : Fin n) (p : i.val+1 < n) :
    cycle α n (some (i,α)) = some (⟨i.val+1,p⟩,α) := by
  change bump α n (some (i,α)) = _
  rw [bump,ite_eq_left rfl,dite_eq_left p]

def plain (n : ℕ) (g : M) : Place n b → Place n b
  | none => none
  | some (i,j) => some (i,g • j)

lemma commute (n : ℕ) (g : M) (h : g • α = α) (r : Place n b) :
    cycle α n (plain n g r) = plain n g (cycle α n r) := by
  change bump α n (plain n g r) = plain n g (bump α n r)
  rcases r with _|⟨i,j⟩
  · by_cases p : 0 < n <;> simp [plain,bump,p,h]
  by_cases e : j = α
  · subst j
    by_cases p : i.val+1 < n <;> simp [plain,bump,p,h]
  have v : g • j ≠ α := fun t => e (MulAction.injective g (t.trans h.symm))
  simp only [plain,bump,ite_eq_right e,ite_eq_right v]

def move (n : ℕ) (g : M) (D : A.B) (r : Place n b) : Place n b :=
  open Classical in
  if D = A.base then (cycle α n).symm (plain n g (cycle α n r)) else plain n g r

lemma move_one (D : A.B) (r : Place n b) : move A α n (1:M) D r = r := by
  have v (p : Place n b) : plain n (1:M) p = p := by
    rcases p with _|⟨i,j⟩ <;> simp [plain]
  unfold move
  simp only [v,Equiv.symm_apply_apply,ite_self]

lemma move_mul (g k : M) (D : A.B) (r : Place n b) :
    move A α n (g*k) D r = move A α n g D (move A α n k D r) := by
  have v (p : Place n b) : plain n (g*k) p = plain n g (plain n k p) := by
    rcases p with _|⟨i,j⟩ <;> simp only [plain,mul_smul]
  unfold move
  split <;> simp only [v,Equiv.apply_symm_apply]

lemma move_fixed (g : M) (h : g • α = α) (D : A.B) (r : Place n b) :
    move A α n g D r = plain n g r := by
  unfold move
  split
  · rw [← commute α n g h,Equiv.symm_apply_apply]
  rfl

end Rows
end
end GS
