module

public import GS.BallAction

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Series
open Module
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) (x : Node d)

lemma tree_distance (g : S.H) (y : Node d) :
    (tree d).dist (g.val x) (g.val y) = (tree d).dist x y :=
  SimpleGraph.Iso.dist_eq
    (⟨MulAction.toPerm g,fun {_ _} => (S.H_act g _ _).symm⟩ : tree d ≃g tree d) x y

lemma distance_pow (g : S.H) (y : Node d) (i : ℕ) :
    (tree d).dist x ((g^i).val y) ≤ (tree d).dist x y + i * (tree d).dist x (g.val x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    change (tree d).dist x (g.val ((g^i).val y)) ≤ _
    have a : (tree d).dist x (g.val ((g^i).val y)) ≤
        (tree d).dist x (g.val x) + (tree d).dist (g.val x) (g.val ((g^i).val y)) :=
      (biregular_tree d).connected.dist_triangle
    rw [S.tree_distance] at a
    rw [Nat.succ_mul]
    omega

/-- At the least moved sphere the preceding disk is fixed pointwise.
Its radius is positive because the first disk is fixed. -/
lemma rank_lower (a : S.ballOne x) {y : Node d} (mv : a.val.val y ≠ y)
    (ht : 2 * (tree d).dist x y ≤ t) :
    t ≤ 2 * (rate (cap d)) * S.rankAt (S.fixes_point x a) t := by
  classical
  let P (n : ℕ) := ∃ z ∈ disk x (n+1), a.val.val z ≠ z
  have ex : ∃ n, P n := ⟨(tree d).dist x y,y,Nat.le_succ _,mv⟩
  let s := Nat.find ex
  have sp : P s := Nat.find_spec ex
  have bound : s ≤ (tree d).dist x y := Nat.find_min' ex ⟨y,Nat.le_succ _,mv⟩
  have pos : 1 ≤ s := by
    by_contra! h
    obtain ⟨z,hz,n⟩ := sp
    rw [show s = 0 by omega] at hz
    exact n (a.property.2 z hz)
  have f : ∀ z ∈ disk x s, a.val.val z = z := by
    intro z hz
    by_contra n
    exact Nat.find_min ex (show s-1 < s by omega)
      ⟨z,by rwa [Nat.sub_add_cancel pos],n⟩
  have u := S.deep_movement (S.ballIncl x a) (S.fixes_point x a) s pos f sp
    (show s ≤ t by omega)
  rw [Nat.mul_comm (S.rankAt _ _)] at u
  rw [Nat.mul_assoc]
  omega

variable {x} {S}
def rowMap (A : Subgroup S.H) (g : S.H)
    (h : ∀ i : ℕ, cj (g^i) A ≤ S.ballOne x) (i : ℕ) : A →* S.ballOne x :=
  (((MulAut.conj (g^i)).toMonoidHom.comp A.subtype)).codRestrict (S.ballOne x)
    fun a => h i ⟨a.val,a.property,rfl⟩

lemma row_mem (A : Subgroup S.H) (g : S.H)
    (h : ∀ i : ℕ, cj (g^i) A ≤ S.ballOne x) (i : ℕ) (a : A) :
    (rowMap A g h i a).val ∈ cj (g^i) A := ⟨a.val,a.property,rfl⟩

lemma row_moves (A : Subgroup S.H) (g : S.H)
    (h : ∀ i : ℕ, cj (g^i) A ≤ S.ballOne x) (i : ℕ) (a : A) (y : Node d)
    (mv : a.val.val y ≠ y) :
    (rowMap A g h i a).val.val ((g^i).val y) ≠ (g^i).val y := by
  change (g^i).val (a.val.val ((g^i).val.symm ((g^i).val y))) ≠ (g^i).val y
  rw [Equiv.symm_apply_apply]
  exact (g^i).val.injective.ne mv

end Series
end
end GS
