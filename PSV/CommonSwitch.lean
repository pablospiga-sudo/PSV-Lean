module

public import PSV.RowSwitch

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

def swapped (x : A.C m) (r : ℕ) (D : A.B) := A.value x.val (A.flip m r D) D

lemma swapped_label (e : m%2 = 0) (x : A.C m) (r : ℕ) (D : A.B)
    (p : r ≤ m) (q : r = 0 → D = A.base) :
    A.swapped x r D ∈ A.H ∧ A.pi (A.swapped x r D) = A.cocycle x.val.top D :=
  A.value_label x _ _ (A.flip_ok e r D p q).1 (A.flip_ok e r D p q).2

lemma new_top (e : m%2 = 0) (x : A.C m) :
    A.pi (A.swapped x 0 A.base) = A.pi x.val.top :=
  (A.swapped_label e x 0 A.base (Nat.zero_le _) (fun _ => rfl)).2.trans (A.cocycle_base x.property)

def switch (e : m%2 = 0) (x : A.C m) : A.C m :=
  ⟨{ top := A.swapped x 0 A.base
     entry := fun i D => A.swapped x (i.val+1) D
     fixes := fun i D => (A.swapped_label e x _ D i.isLt (by omega)).1
     label := fun i D => by
       rw [(A.swapped_label e x _ D i.isLt (by omega)).2]
       unfold cocycle
       rw [A.new_top e] },
    (A.swapped_label e x 0 A.base (Nat.zero_le _) (fun _ => rfl)).1⟩

lemma value_switch (e : m%2 = 0) (x : A.C m) (r : ℕ) (D : A.B)
    (p : r ≤ m) (q : r = 0 → D = A.base) :
    A.value (A.switch e x).val r D = A.value x.val (A.flip m r D) D := by
  cases r with
  | zero => rw [q rfl];rfl
  | succ i => rw [value,dite_eq_left (show i < m from p)];rfl

lemma C_ext {x y : A.C m} (h : ∀ r D, r ≤ m → (r = 0 → D = A.base) →
    A.value x.val r D = A.value y.val r D) : x = y := by
  refine Subtype.ext (A.X_ext (h 0 A.base (Nat.zero_le _) fun _ => rfl) (fun i D => ?_))
  simpa only [A.value_pos] using h (i.val+1) D i.isLt (by omega)

lemma switch_twice (e : m%2 = 0) : Function.Involutive (A.switch e) := by
  intro x
  apply A.C_ext
  intro r D p q
  obtain ⟨a,b⟩ := A.flip_ok e r D p q
  rw [A.value_switch e _ _ _ p q,A.value_switch e _ _ _ a b,A.flip_flip e _ _ p q]

lemma switch_mul (e : m%2 = 0) (x y : A.C m) :
    A.switch e (x*y) = A.switch e x * A.switch e y := by
  apply A.C_ext
  intro r D p q
  have t : A.pi (A.switch e y).val.top = A.pi y.val.top := A.new_top e y
  have u : r = 0 → A.pi y.val.top D = A.base := fun h =>
    (congrArg (A.pi y.val.top) (q h)).trans (A.H_pi y.property)
  rw [A.value_switch e _ _ _ p q,Subgroup.coe_mul,Subgroup.coe_mul,A.value_mul,
    A.value_mul,t,A.value_switch e _ _ _ p q,A.value_switch e _ _ _ p u,A.flip_move]

def sigma (e : m%2 = 0) : A.C m ≃* A.C m where
  toFun := A.switch e
  invFun := A.switch e
  left_inv := A.switch_twice e
  right_inv := A.switch_twice e
  map_mul' := A.switch_mul e

end Failure
end Converse
end
end PSV
