module
public import GS.RowShift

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

def cell (x : A.X (n*b)) : Place n b → A.B → L
  | none, _ => x.top
  | some ij, D => x.entry (finProdFinEquiv ij) D

lemma cell_mul (x y : A.X (n*b)) (r : Place n b) (D : A.B) :
    cell A (x*y) r D = cell A x r (A.pi y.top D) * cell A y r D := by
  cases r <;> rfl

lemma cell_ext {x y : A.C (n*b)}
    (e : ∀ r : Place n b, ∀ D, (r = none → D = A.base) → cell A x.val r D = cell A y.val r D) :
    x = y := by
  refine Subtype.ext (A.X_ext (e none _ (fun _ => rfl)) (fun i D => ?_))
  obtain ⟨ij,rfl⟩ := finProdFinEquiv.surjective i
  exact e (some ij) D (by simp)

lemma move_ok (g : M) (r : Place n b) (D : A.B) (h : r = none → D = A.base) :
    move A α n g D r = none → D = A.base := by
  by_cases t : D = A.base
  · exact fun _ => t
  rw [move,ite_eq_right t]
  rcases r with _|⟨i,j⟩
  · exact fun _ => h rfl
  simp [plain]

lemma cell_label (x : A.C (n*b)) (r : Place n b) (D : A.B) (h : r = none → D = A.base) :
    cell A x.val r D ∈ A.H ∧ A.pi (cell A x.val r D) = A.cocycle x.val.top D := by
  cases r with
  | none => rw [h rfl];exact ⟨x.property,(A.cocycle_base x.property).symm⟩
  | some ij => exact ⟨x.val.fixes _ _,x.val.label _ _⟩

def takeCell (g : M) (x : A.C (n*b)) (r : Place n b) (D : A.B) :=
  cell A x.val (move A α n g D r) D

lemma take_label (g : M) (x : A.C (n*b)) (r : Place n b) (D : A.B) (h : r = none → D = A.base) :
    takeCell A α g x r D ∈ A.H ∧
    A.pi (takeCell A α g x r D) = A.cocycle x.val.top D :=
  cell_label A x _ _ (move_ok A α g r D h)

lemma same_top (g : M) (x : A.C (n*b)) :
    A.pi (takeCell A α g x none A.base) = A.pi x.val.top :=
  (take_label A α g x none A.base (fun _ => rfl)).2.trans (A.cocycle_base x.property)

def pull (g : M) (x : A.C (n*b)) : A.C (n*b) :=
  ⟨{top := takeCell A α g x none A.base
    entry := fun i D => takeCell A α g x (some (finProdFinEquiv.symm i)) D
    fixes := fun i D => (take_label A α g x _ D (by simp : some (finProdFinEquiv.symm i) = none →
      D = A.base)).1
    label := fun i D => by
      rw [(take_label A α g x (some (finProdFinEquiv.symm i)) D (by simp)).2]
      unfold Failure.cocycle
      rw [same_top]},
   (take_label A α g x _ _ (fun _ => rfl)).1⟩

lemma read_pull (g : M) (x : A.C (n*b)) (r : Place n b) (D : A.B) (h : r = none → D = A.base) :
    cell A (pull A α g x).val r D = cell A x.val (move A α n g D r) D := by
  cases r with
  | none => rw [h rfl];rfl
  | some ij =>
    change takeCell A α g x (some (finProdFinEquiv.symm (finProdFinEquiv ij))) D = _
    rw [Equiv.symm_apply_apply];rfl

lemma pull_id (x : A.C (n*b)) : pull A α (1:M) x = x := by
  apply cell_ext A
  intro r D h
  rw [read_pull A α _ _ r D h,move_one]

lemma pull_pull (g k : M) (x : A.C (n*b)) :
    pull A α g (pull A α k x) = pull A α (k*g) x := by
  apply cell_ext A
  intro r D h
  rw [read_pull A α _ _ r D h,read_pull A α _ _ _ D (move_ok A α g r D h),
    read_pull A α _ _ r D h,move_mul]

lemma pull_mul (g : M) (x y : A.C (n*b)) :
    pull A α g (x*y) = pull A α g x * pull A α g y := by
  apply cell_ext A
  intro r D h
  have t : A.pi (pull A α g y).val.top = A.pi y.val.top := same_top A α g y
  have u : A.pi y.val.top D = A.base ↔ D = A.base := by
    conv => lhs;rhs;rw [← A.H_pi y.property]
    exact (A.pi y.val.top).injective.eq_iff
  have v : move A α n g (A.pi y.val.top D) r = move A α n g D r := by
    unfold move
    by_cases k : D = A.base
    · rw [ite_eq_left (u.mpr k),ite_eq_left k]
    rw [ite_eq_right (mt u.mp k),ite_eq_right k]
  rw [read_pull A α _ _ r D h,Subgroup.coe_mul,Subgroup.coe_mul,cell_mul,cell_mul,t,
    read_pull A α _ _ r D h,read_pull A α _ _ r _ (fun e => u.mpr (h e)),v]

def rightAut (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) : M →* MulAut (A.C (n*b)) where
  toFun g :=
    { toFun := pull A α g⁻¹
      invFun := pull A α g
      left_inv := fun x => by rw [pull_pull,inv_mul_cancel,pull_id]
      right_inv := fun x => by rw [pull_pull,mul_inv_cancel,pull_id]
      map_mul' := pull_mul A α g⁻¹ }
  map_one' := MulEquiv.ext fun x => by
    change pull A α (1:M)⁻¹ x = x
    rw [inv_one,pull_id]
  map_mul' g h := MulEquiv.ext fun x => by
    change pull A α (g*h)⁻¹ x = pull A α g⁻¹ (pull A α h⁻¹ x)
    rw [pull_pull,mul_inv_rev]

end Rows
end
end GS
