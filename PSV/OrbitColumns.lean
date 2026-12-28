module

public import PSV.Statements

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}

/-- Witnesses for failure of semiprimitivity. The chosen point is fixed by
a specified nonidentity element of the intransitive normal subgroup. -/
structure Failure (L : Subgroup (Equiv.Perm (Fin d))) where
  tr : Transitive L
  J : Subgroup (Equiv.Perm (Fin d))
  sub : J ≤ L
  norm : Normalizes L J
  intrans : ¬ Transitive J
  x : Fin d
  bad : ∃ a ∈ J, a x = x ∧ a ≠ 1

lemma obstruction (t : Transitive L) (s : ¬ Semiprimitive L) : Nonempty (Failure L) := by
  by_contra v
  apply s
  refine ⟨t, fun J sub norm => or_iff_not_imp_left.mpr fun h a m x e => ?_⟩
  by_contra a0
  exact v ⟨⟨t,J,sub,norm,h,x,a,m,e,a0⟩⟩

namespace Failure
variable (A : Failure L)

abbrev B := Quotient (orbitRel A.J (Fin d))
def col (y : Fin d) : A.B := Quotient.mk _ y
def base := A.col A.x

lemma same_col (x y : Fin d) :
    A.col x = A.col y ↔ ∃ k ∈ A.J, k y = x := by
  rw [col,col,Quotient.eq,orbitRel_apply,mem_orbit_iff]
  exact ⟨fun ⟨k,e⟩ => ⟨k.val,k.property,e⟩,fun ⟨k,m,e⟩ => ⟨⟨k,m⟩,e⟩⟩

def move (g : L) : A.B → A.B :=
  Quotient.map g.val (by
    intro x y h
    obtain ⟨k,m,e⟩ := (A.same_col x y).mp (Quotient.sound h)
    apply Quotient.exact
    apply (A.same_col _ _).mpr
    exact ⟨_,A.norm _ g.property _ m,by
      change g.val (k (g.val.symm (g.val y))) = g.val x
      rw [Equiv.symm_apply_apply,e]⟩)

lemma move_mul (g h : L) (D : A.B) : A.move (g*h) D = A.move g (A.move h D) := by
  induction D using Quotient.inductionOn
  rfl

lemma move_one (D : A.B) : A.move 1 D = D := by
  induction D using Quotient.inductionOn
  rfl

def pi : L →* Equiv.Perm A.B where
  toFun g :=
    { toFun := A.move g
      invFun := A.move g⁻¹
      left_inv := fun D => by rw [← A.move_mul,inv_mul_cancel,A.move_one]
      right_inv := fun D => by rw [← A.move_mul,mul_inv_cancel,A.move_one] }
  map_one' := Equiv.Perm.ext (A.move_one)
  map_mul' g h := Equiv.Perm.ext (A.move_mul g h)

lemma pi_col (g : L) (y : Fin d) : A.pi g (A.col y) = A.col (g.val y) := rfl

lemma in_kernel (g : L) (m : g.val ∈ A.J) : A.pi g = 1 := by
  apply Equiv.Perm.ext
  intro D
  induction D using Quotient.inductionOn with
  | h y => exact (A.same_col _ y).mpr ⟨_,m,rfl⟩

lemma on_columns (D E : A.B) : ∃ g : L, A.pi g D = E := by
  induction D using Quotient.inductionOn with
  | h x =>
    induction E using Quotient.inductionOn with
    | h y =>
      obtain ⟨g,m,e⟩ := A.tr x y
      exact ⟨⟨g,m⟩,congrArg A.col e⟩

lemma other : ∃ D : A.B, D ≠ A.base := by
  by_contra! h
  exact A.intrans fun x y => (A.same_col y x).mp ((h _).trans (h _).symm)

abbrev H := stabilizer L A.x
abbrev N := A.H ⊓ A.pi.ker

lemma H_pi {g : L} (h : g ∈ A.H) : A.pi g A.base = A.base :=
  congrArg A.col (show g.val A.x = A.x from mem_stabilizer_iff.mp h)

lemma lift_fixer {g : L} (h : A.pi g A.base = A.base) :
    ∃ a ∈ A.H, A.pi a = A.pi g := by
  obtain ⟨k,m,e⟩ := (A.same_col A.x (g.val A.x)).mp h.symm
  let b : L := ⟨k,A.sub m⟩
  exact ⟨b*g,mem_stabilizer_iff.mpr e,by rw [map_mul,A.in_kernel b m,one_mul]⟩

lemma N_two : 2 ≤ Nat.card A.N := by
  obtain ⟨a,m,e,u⟩ := A.bad
  let g : L := ⟨a,A.sub m⟩
  let z : A.N := ⟨g,mem_stabilizer_iff.mpr e,A.in_kernel g m⟩
  let _ : Nontrivial A.N := ⟨z,1,fun v => u (congrArg (fun w : A.N => w.val.val) v)⟩
  let _ := Fintype.ofFinite A.N
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end Failure
end Converse
end
end PSV
