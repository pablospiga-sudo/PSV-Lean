module
public import GS.Vertex

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Converse
namespace Amalgam
variable {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))}
variable {X Y G : Type} [Group X] [Group Y] [Group G]
variable (P : Labelling X L) (Q : Labelling Y M) (σ : P.edge ≃* Q.edge)

/-- No common nontrivial normal subgroup under the specified identification. -/
def Faithful : Prop :=
  ∀ (R : Subgroup X) (T : Subgroup Y), R.Normal → T.Normal → R ≤ P.edge → T ≤ Q.edge →
    (∀ z : P.edge, z.val ∈ R ↔ (σ z).val ∈ T) → R = ⊥

structure Completion (G : Type) [Group G] where
  left : X →* G
  right : Y →* G
  linj : Function.Injective left
  rinj : Function.Injective right
  matching : ∀ z : P.edge, left z.val = right (σ z).val
  exactLeft : ∀ x, left x ∈ right.range → x ∈ P.edge
  gen : ∀ R : Subgroup G, (∀ x, left x ∈ R) → (∀ y, right y ∈ R) → ∀ g, g ∈ R

/-- Coordinates for the regular action, with the common subgroup acting in
the first coordinate. We use the inverse to label the right coset. -/
def row (x : X) := P.point x⁻¹
def rep (i : Fin a) := (P.points i).choose
lemma rep_point (i : Fin a) : P.point (rep P i) = i := (P.points i).choose_spec
lemma row_stable (z : P.edge) (x : X) : row P (z.val*x) = row P x := by
  rw [row,row,mul_inv_rev,P.point_mul,(P.mem_edge _).mp (P.edge.inv_mem z.property)]
  rfl

def splitRow : X ≃ P.edge × Fin a where
  toFun x := (⟨x*rep P (row P x),by
    simpa only [inv_inv] using (P.equal_point _ (x⁻¹)).mp (rep_point P (row P x))⟩,row P x)
  invFun z := z.1.val * (rep P z.2)⁻¹
  left_inv x := mul_inv_cancel_right _ _
  right_inv := by
    rintro ⟨z,i⟩
    have e : row P (z.val * (rep P i)⁻¹) = i := by
      rw [row_stable,row,inv_inv,rep_point]
    exact Prod.ext (Subtype.ext (show z.val * (rep P i)⁻¹ * rep P (row P _) = z.val by
      rw [e,inv_mul_cancel_right])) e

lemma split_mul (z : P.edge) (x : X) :
    splitRow P (z.val*x) = (z*(splitRow P x).1,(splitRow P x).2) := by
  apply Prod.ext _ (row_stable P z x)
  apply Subtype.ext
  change z.val*x*rep P (row P (z.val*x)) = z.val*(x*rep P (row P x))
  rw [row_stable,mul_assoc]

def cross : X × Fin b ≃ Y × Fin a :=
  ((splitRow P).prodCongr (Equiv.refl _)).trans
    (((σ.toEquiv.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).trans
    (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
      (((Equiv.prodAssoc _ _ _).symm).trans ((splitRow Q).symm.prodCongr (Equiv.refl _)))))

lemma cross_def (x : X) (j : Fin b) :
    cross P Q σ (x,j) = ((σ (splitRow P x).1).val * (rep Q j)⁻¹,row P x) := rfl
lemma cross_mul (z : P.edge) (x : X) (j : Fin b) :
    cross P Q σ (z.val*x,j) =
      ((σ z).val * (cross P Q σ (x,j)).1,(cross P Q σ (x,j)).2) := by
  simp only [cross_def,split_mul,map_mul,Subgroup.coe_mul,mul_assoc,row_stable]

def regular (I : Type) : X →* Equiv.Perm (X × I) where
  toFun a :=
    { toFun := fun z => (a * z.1,z.2)
      invFun := fun z => (a⁻¹ * z.1,z.2)
      left_inv := fun _ => Prod.ext (inv_mul_cancel_left a _) rfl
      right_inv := fun _ => Prod.ext (mul_inv_cancel_left a _) rfl }
  map_one' := Equiv.Perm.ext (fun _ => Prod.ext (one_mul _) rfl)
  map_mul' _ _ := Equiv.Perm.ext (fun _ => Prod.ext (mul_assoc _ _ _) rfl)

lemma reg_inj {I : Type} (i : I) : Function.Injective (regular (X:=X) I) := by
  intro x y e
  have t := congrArg (fun p : Equiv.Perm (X × I) => (p (1,i)).1) e
  exact mul_right_cancel (show x*1 = y*1 from t)

def other : Y →* Equiv.Perm (X × Fin b) :=
  (cross P Q σ).symm.permCongrHom.toMonoidHom.comp (regular (Fin a))

lemma other_act (y : Y) (p : X × Fin b) : cross P Q σ (other P Q σ y p) =
    regular (Fin a) y (cross P Q σ p) :=
  (cross P Q σ).apply_symm_apply _

lemma matching (z : P.edge) : regular (Fin b) z.val = other P Q σ (σ z).val := by
  apply Equiv.Perm.ext
  rintro ⟨x,j⟩
  apply (cross P Q σ).injective
  rw [other_act]
  exact cross_mul P Q σ z x j

lemma exactLeft (x : X) (y : Y) (e : regular (Fin b) x = other P Q σ y) : x ∈ P.edge := by
  have k := other_act P Q σ y (1,Q.x)
  rw [← e] at k
  have t : row P (x*1) = row P 1 := congrArg Prod.snd k
  rw [mul_one,row,row,inv_one,P.point_one,← P.mem_edge] at t
  exact P.edge.inv_mem_iff.mp t


def generated := (regular (X:=X) (Fin b)).range ⊔ (other P Q σ).range

def complete : Completion P Q σ (generated P Q σ) where
  left := (regular (Fin b)).codRestrict _ (fun x => le_sup_left (b:=(other P Q σ).range)
    (show regular (Fin b) x ∈ (regular (X:=X) (Fin b)).range from ⟨x,rfl⟩))
  right := (other P Q σ).codRestrict _ (fun y =>
    (show (other P Q σ).range ≤ generated P Q σ from le_sup_right) ⟨y,rfl⟩)
  linj _ _ e := reg_inj Q.x (congrArg Subtype.val e)
  rinj _ _ e := reg_inj P.x ((cross P Q σ).symm.permCongrHom.injective (congrArg Subtype.val e))
  matching z := Subtype.ext (matching P Q σ z)
  exactLeft x := by
    rintro ⟨y,h⟩
    exact exactLeft P Q σ x y (congrArg Subtype.val h.symm)
  gen R h k g := by
    have t : generated P Q σ ≤ R.map (generated P Q σ).subtype := by
      apply sup_le
      · rintro _ ⟨x,rfl⟩
        exact ⟨_,h x,rfl⟩
      rintro _ ⟨y,rfl⟩
      exact ⟨_,k y,rfl⟩
    obtain ⟨w,m,e⟩ := t g.property
    exact (Subtype.ext e : w = g) ▸ m

end Amalgam
end
end GS
