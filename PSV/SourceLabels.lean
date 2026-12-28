module

public import PSV.OrbitColumns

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

def transporter (D : A.B) : L :=
  if D = A.base then 1 else (A.on_columns A.base D).choose

lemma transport (D : A.B) : A.pi (A.transporter D) A.base = D := by
  unfold transporter
  split
  · next e => rw [map_one,e];rfl
  exact (A.on_columns A.base D).choose_spec

/-- Left actions give the transporter at the target on the left. -/
def cocycle (g : L) (D : A.B) :=
  (A.pi (A.transporter (A.pi g D)))⁻¹ * A.pi g * A.pi (A.transporter D)

lemma cocycle_one (D : A.B) : A.cocycle 1 D = 1 := by simp [cocycle]

lemma cocycle_mul (g h : L) (D : A.B) :
    A.cocycle (g*h) D = A.cocycle g (A.pi h D) * A.cocycle h D := by
  unfold cocycle
  rw [map_mul,Equiv.Perm.mul_apply]
  simp only [mul_assoc,mul_inv_cancel_left]

lemma cocycle_inv (g : L) (D : A.B) :
    A.cocycle g⁻¹ D = (A.cocycle g (A.pi g⁻¹ D))⁻¹ := by
  have v := A.cocycle_mul g g⁻¹ D
  rw [mul_inv_cancel,cocycle_one] at v
  exact eq_inv_of_mul_eq_one_right v.symm

lemma cocycle_base {g : L} (h : g ∈ A.H) : A.cocycle g A.base = A.pi g := by
  rw [cocycle,A.H_pi h,transporter,ite_eq_left rfl,map_one,inv_one,one_mul,mul_one]

lemma lift_label (g : L) (D : A.B) : ∃ a ∈ A.H, A.pi a = A.cocycle g D := by
  let k := (A.transporter (A.pi g D))⁻¹ * g * A.transporter D
  have h : A.pi k = A.cocycle g D := by simp only [k,map_mul,map_inv,cocycle]
  rw [← h]
  apply A.lift_fixer
  rw [h,cocycle,Equiv.Perm.mul_apply,A.transport,Equiv.Perm.mul_apply]
  change (A.pi _).symm _ = _
  rw [Equiv.symm_apply_eq,A.transport]

structure X (m : ℕ) where
  top : L
  entry : Fin m → A.B → L
  fixes : ∀ i D, entry i D ∈ A.H
  label : ∀ i D, A.pi (entry i D) = A.cocycle top D

lemma X_ext {x y : A.X m} (e : x.top = y.top) (f : ∀ i D, x.entry i D = y.entry i D) :
    x = y := by
  have u := funext fun i => funext (f i)
  cases x;cases y;congr

instance finite_X (m : ℕ) : Finite (A.X m) :=
  Finite.of_injective (fun x => (x.top,x.entry)) (fun _ _ h =>
    A.X_ext (congrArg Prod.fst h) (fun i D => congrFun (congrFun (congrArg Prod.snd h) i) D))

instance rowMul (m : ℕ) : Mul (A.X m) where
  mul x y :=
    { top := x.top * y.top
      entry := fun i D => x.entry i (A.pi y.top D) * y.entry i D
      fixes := fun i D => A.H.mul_mem (x.fixes _ _) (y.fixes _ _)
      label := fun i D => by rw [map_mul,x.label,y.label,A.cocycle_mul] }

instance rowOne (m : ℕ) : One (A.X m) where
  one := ⟨1,fun _ _ => 1,fun _ _ => one_mem _,fun _ D => (map_one A.pi).trans (A.cocycle_one D).symm⟩

instance rowInv (m : ℕ) : Inv (A.X m) where
  inv x :=
    { top := x.top⁻¹
      entry := fun i D => (x.entry i (A.pi x.top⁻¹ D))⁻¹
      fixes := fun _ _ => A.H.inv_mem (x.fixes _ _)
      label := fun i D => by rw [map_inv,x.label,A.cocycle_inv] }

lemma entry_mul (x y : A.X m) (i : Fin m) (D : A.B) :
    (x*y).entry i D = x.entry i (A.pi y.top D) * y.entry i D := rfl
lemma top_mul (x y : A.X m) : (x*y).top = x.top * y.top := rfl

instance rowGroup (m : ℕ) : Group (A.X m) where
  mul_assoc x y z := by
    refine A.X_ext (mul_assoc x.top y.top z.top) (fun i D => ?_)
    simp only [entry_mul,top_mul,map_mul,Equiv.Perm.mul_apply,mul_assoc]
  one_mul x := A.X_ext (one_mul x.top) fun i D => one_mul (x.entry i D)
  mul_one x := by
    refine A.X_ext (mul_one x.top) (fun i D => ?_)
    change x.entry i (A.pi 1 D) * 1 = _
    rw [map_one,mul_one];rfl
  inv_mul_cancel x := by
    refine A.X_ext (inv_mul_cancel x.top) (fun i D => ?_)
    change (x.entry i (A.pi x.top⁻¹ (A.pi x.top D)))⁻¹ * x.entry i D = 1
    rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
    exact inv_mul_cancel _

def projection (m : ℕ) : A.X m →* L := ⟨⟨X.top,rfl⟩,fun _ _ => rfl⟩

lemma onto (m : ℕ) : Function.Surjective (A.projection m) := by
  intro g
  choose f h e using A.lift_label g
  exact ⟨⟨g,fun _ => f, fun _ => h,fun _ => e⟩,rfl⟩

abbrev C (m : ℕ) := A.H.comap (A.projection m)

end Failure
end Converse
end
end PSV
