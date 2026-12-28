module

public import PSV.Statements
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# The index part of Lemma 2.1

The two endpoints are already fixed. On each star only the other d-1
neighbours can move. This works for arbitrary A, without normality or
semiprimitivity. The separate assertion about p-groups remains open here.
-/
@[expose] public section

namespace PSV
open SimpleGraph MulAction Subgroup
universe u v
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : ℕ} {x y : V}

/-- The radius-r ball kernel in A, using closed graph balls. -/
def ballKernel (Γ : SimpleGraph V) (A : Subgroup G) (x : V) (r : ℕ) : Subgroup G :=
  A ⊓ fixingSubgroup G {z | Γ.dist x z ≤ r}

def arcGroup (A : Subgroup G) (x y : V) : Subgroup G :=
  A ⊓ (stabilizer G x ⊓ stabilizer G y)

def offStar (Γ : SimpleGraph V) (x y : V) := {z : V // Γ.Adj x z ∧ z ≠ y}

theorem offStar_equiv (e : Γ.Adj x y) (lab : Γ.neighborSet x ≃ Fin d) :
    Nonempty (offStar Γ x y ≃ Fin (d - 1)) := by
  classical
  let _ := Fintype.ofEquiv (Fin d) lab.symm
  let c : Γ.neighborSet x := ⟨y,e⟩
  let f : offStar Γ x y ≃ {z : Γ.neighborSet x // z ≠ c} :=
    { toFun := fun z => ⟨⟨z.val, z.property.1⟩, fun h => z.property.2 (congrArg Subtype.val h)⟩
      invFun := fun z => ⟨z.val.val, z.val.property, fun h => z.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨f.trans (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun z => z = c), Fintype.card_subtype_eq,
      Fintype.card_congr lab, Fintype.card_fin]))⟩

@[instance_reducible] def offAction (p : Preserves Γ G) {E : Subgroup G}
    (fx : E ≤ stabilizer G x) (fy : E ≤ stabilizer G y) :
    MulAction E (offStar Γ x y) where
  smul g z := ⟨g.val • z.val, by
    have h := (p g.val x z.val).mp z.property.1
    rw [mem_stabilizer_iff.mp (fx g.property)] at h
    refine ⟨h, fun eq => z.property.2 ?_⟩
    exact (MulAction.toPerm g.val).injective
      (eq.trans (mem_stabilizer_iff.mp (fy g.property)).symm)⟩
  one_smul z := Subtype.ext (one_smul G z.val)
  mul_smul g h z := Subtype.ext (mul_smul g.val h.val z.val)

def offHom (p : Preserves Γ G) {E : Subgroup G}
    (fx : E ≤ stabilizer G x) (fy : E ≤ stabilizer G y) :
    E →* Equiv.Perm (offStar Γ x y) :=
  letI := offAction p fx fy
  toPermHom _ _

theorem off_kernel (hc : Γ.Connected) (p : Preserves Γ G)
    {A E : Subgroup G} (ea : E ≤ A) (fx : E ≤ stabilizer G x) (fy : E ≤ stabilizer G y) :
    (offHom p fx fy).ker = (ballKernel Γ A x 1).subgroupOf E := by
  apply SetLike.ext
  intro g
  rw [MonoidHom.mem_ker, mem_subgroupOf, ballKernel, Subgroup.mem_inf, mem_fixingSubgroup_iff]
  constructor
  · intro h
    refine ⟨ea g.property, ?_⟩
    intro z hz
    change Γ.dist x z ≤ 1 at hz
    by_cases zero : Γ.dist x z = 0
    · rw [← hc.dist_eq_zero_iff.mp zero]
      exact mem_stabilizer_iff.mp (fx g.property)
    by_cases zy : z = y
    · subst z
      exact mem_stabilizer_iff.mp (fy g.property)
    let w : offStar Γ x y := ⟨z, dist_eq_one_iff_adj.mp (by omega), zy⟩
    exact congrArg Subtype.val (DFunLike.congr_fun h w)
  · rintro ⟨_, h⟩
    apply Equiv.Perm.ext
    intro z
    exact Subtype.ext (h z.val (dist_eq_one_iff_adj.mpr z.property.1).le)

theorem edge_kernel_index (hc : Γ.Connected) (p : Preserves Γ G) (A : Subgroup G)
    (e : Γ.Adj x y) (lx : Γ.neighborSet x ≃ Fin d) (ly : Γ.neighborSet y ≃ Fin d) :
    0 < (ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1).relIndex (arcGroup A x y) ∧
    (ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1).relIndex (arcGroup A x y)
      ≤ (d - 1).factorial ^ 2 := by
  classical
  let E := arcGroup A x y
  have ea : E ≤ A := inf_le_left
  have fx : E ≤ stabilizer G x := fun _ h => h.2.1
  have fy : E ≤ stabilizer G y := fun _ h => h.2.2
  obtain ⟨ex⟩ := offStar_equiv e lx
  obtain ⟨ey⟩ := offStar_equiv e.symm ly
  let _ := Fintype.ofEquiv (Fin (d-1)) ex.symm
  let _ := Fintype.ofEquiv (Fin (d-1)) ey.symm
  let f := (offHom p fx fy).prod (offHom p fy fx)
  have ker : f.ker = (ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1).subgroupOf E := by
    rw [MonoidHom.ker_prod, off_kernel hc p ea, off_kernel hc p ea]
    rfl
  change 0 < ((ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1).subgroupOf E).index ∧ _
  unfold Subgroup.relIndex
  rw [← ker, index_ker]
  refine ⟨Nat.card_pos, f.range.card_le_card_group.trans ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_congr ex, Fintype.card_congr ey,
    Fintype.card_fin, pow_two]

end PSV
