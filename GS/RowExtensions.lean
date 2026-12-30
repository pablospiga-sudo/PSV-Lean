module
public import GS.RowPerm
public import GS.RealisePair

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

open SemidirectProduct
def idx (n : ℕ) (g : M) (i : Fin (n*b)) : Fin (n*b) :=
  let p := (finProdFinEquiv (m:=n) (n:=b)).symm i
  finProdFinEquiv (p.1,g • p.2)

lemma idx_at (g : M) (i : Fin n) (j : Fin b) :
    idx n g (finProdFinEquiv (i,j)) = finProdFinEquiv (i,g • j) := by
  simp only [idx,Equiv.symm_apply_apply]

def permute (g : M) (x : A.X (n*b)) : A.X (n*b) :=
  ⟨x.top,fun i D => x.entry (idx n g i) D,fun _ _ => x.fixes _ _,fun _ _ => x.label _ _⟩

lemma permute_id (x : A.X (n*b)) : permute A (1:M) x = x := by
  refine A.X_ext rfl ?_
  intro i D
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [permute,idx_at,one_smul]

lemma permute_perm (g h : M) (x : A.X (n*b)) :
    permute A g (permute A h x) = permute A (h*g) x := by
  refine A.X_ext rfl ?_
  intro i D
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [permute,idx_at,mul_smul]

def leftAut (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) :
    stabilizer M α →* MulAut (A.X (n*b)) where
  toFun g :=
    { toFun := permute A g.val⁻¹
      invFun := permute A g.val
      left_inv := fun x => by rw [permute_perm,inv_mul_cancel,permute_id]
      right_inv := fun x => by rw [permute_perm,mul_inv_cancel,permute_id]
      map_mul' := fun _ _ => A.X_ext rfl (fun _ _ => rfl) }
  map_one' := MulEquiv.ext fun x => by
    change permute A (1:M)⁻¹ x = x
    rw [inv_one,permute_id]
  map_mul' g h := MulEquiv.ext fun x => by
    change permute A (g.val*h.val)⁻¹ x = permute A g.val⁻¹ (permute A h.val⁻¹ x)
    rw [permute_perm,mul_inv_rev]

lemma compatible (g : stabilizer M α) (x : A.C (n*b)) :
    (rightAut A α M n g.val x).val = leftAut A α M n g x.val := by
  have t : g.val⁻¹ • α = α := mem_stabilizer_iff.mp ((stabilizer M α).inv_mem g.property)
  apply A.X_ext
  · change takeCell A α g.val⁻¹ x none A.base = x.val.top
    rw [takeCell,move_fixed A α _ t];rfl
  intro i D
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  change takeCell A α g.val⁻¹ x (some (finProdFinEquiv.symm (finProdFinEquiv (k,j)))) D =
    x.val.entry (idx n g.val⁻¹ (finProdFinEquiv (k,j))) D
  rw [Equiv.symm_apply_apply,takeCell,move_fixed A α _ t,idx_at];rfl

abbrev X₀ (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) :=
  A.X (n*b) ⋊[leftAut A α M n] stabilizer M α
abbrev X₁ (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) :=
  A.C (n*b) ⋊[rightAut A α M n] M

instance finiteExtension {N K : Type} [Group N] [Group K] [Finite N] [Finite K]
    (φ : K →* MulAut N) : Finite (N ⋊[φ] K) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

def top (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) : X₀ A α M n →* L where
  toFun x := x.left.top
  map_one' := rfl
  map_mul' _ _ := rfl

def first (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) : Labelling (X₀ A α M n) L where
  proj := top A α M n
  onto g := by
    obtain ⟨x,h⟩ := A.onto (n*b) g
    exact ⟨inl x,h⟩
  x := A.x
  tr := A.tr

def second (t : Transitive M) (n : ℕ) : Labelling (X₁ A α M n) M :=
  ⟨rightHom,rightHom_surjective,α,t⟩

variable (t : Transitive M)

def across (n : ℕ) : (first A α M n).edge ≃* (second A α t n).edge where
  toFun x := ⟨⟨⟨x.val.left,x.property⟩,x.val.right.val⟩,x.val.right.property⟩
  invFun y := ⟨⟨y.val.left.val,⟨y.val.right,y.property⟩⟩,y.val.left.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    apply Subtype.ext
    change x.val.left * leftAut A α M n x.val.right y.val.left =
      x.val.left * (rightAut A α M n x.val.right.val (⟨y.val.left,y.property⟩ : A.C (n*b))).val
    rw [compatible]

end Rows
end
end GS
