module

public import PSV.Displacement
public import PSV.RowBound

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Series
open Module
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) (x : Node d)

open Operators

lemma pull_bound {P G : Type u} [Group P] [Group G] {K : Type w} [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {M N b : ℕ} (f : ℕ → G →* P) (r : P →* End K V)
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ u v, Commute (f i u) (f j v))
    (a : G) {qs : List (Factor (Operators.D (⊤ : Subalgebra K (MonoidAlgebra K G))))}
    (ha : MonoidAlgebra.of K G a - 1 = (qs.map Operators.term).sum)
    (m : 3 ≤ M) (small : (finrank K V)^2 < N^3)
    (large : ∀ i < M*N, t ≤ 2 * b * rk (r (f i a) - 1)) :
    M*t ≤ 2*b * (2 * qs.length * finrank K V) :=
  finite_row (fun i => r.comp (f i)) (fun _ _ h u v => (comm h u v).map r)
    a ha m small large

/-- A row of conjugates inside B₁(x) has trivial third abstract derived group. -/
theorem row_third (A : Subgroup S.H) (g : S.H)
    (inside : ∀ i : ℕ, cj (g^i) A ≤ S.ballOne x)
    (comm : ∀ i j : ℕ, i ≠ j → cj (g^i) A ≤ centralizer (cj (g^j) A : Set S.H)) :
    Subgroup.derivedSeries A 3 = ⊥ := by
  classical
  let _ := Fact.mk S.prime
  refine eq_bot_iff.mpr fun a ha => Subgroup.mem_bot.mpr ?_
  by_contra ne
  obtain ⟨y,mv⟩ : ∃ y, a.val.val y ≠ y := by
    by_contra! h
    exact ne (Subtype.ext (Subtype.ext (Equiv.Perm.ext h)))
  obtain ⟨qs,hq⟩ := expand (third_derived (K := ZMod c.2.2.val)
    (MonoidAlgebra.of (ZMod c.2.2.val) A) ha)
  let C := Nat.clog 2 (rateBase d h)
  let b := 2*(d-1)
  obtain ⟨M,N,t,hm,dist,small,strict⟩ := parameters b qs.length C
    ((tree d).dist x y) ((tree d).dist x (g.val x))
  let _ := (S.elementary x t).group
  let _ : Module (ZMod c.2.2.val) (Additive (S.W x t)) := (S.elementary x t).vector
  let _ : Module.Finite (ZMod c.2.2.val) (Additive (S.W x t)) := Module.Finite.of_finite
  have dim : finrank (ZMod c.2.2.val) (Additive (S.W x t)) ≤ C*(t+1) :=
    (S.dimensions x t).2
  let f := rowMap A g inside
  have pair : ∀ ⦃i j⦄, i ≠ j → ∀ u v, Commute (f i u) (f j v) := by
    intro i j h u v
    exact Subtype.ext (mem_centralizer_iff.mp
      (comm j i h.symm (row_mem A g inside j v)) _ (row_mem A g inside i u))
  have sz := lt_of_le_of_lt (Nat.pow_le_pow_left dim 2) small
  apply strict.not_ge
  refine le_trans (pull_bound (K := ZMod c.2.2.val) (V := Additive (S.W x t))
    (b := b) (t := t) f (S.ballRep x t) pair a hq hm sz ?_)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dim))
  intro i hi
  have dl := (S.distance_pow x g y i).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hi.le) _)
  exact S.rank_lower x (f i a) (row_moves A g inside i a y mv)
    ((Nat.mul_le_mul_left 2 dl).trans dist)

theorem no_row (A : Subgroup S.H) (g : S.H)
    (inside : ∀ i : ℕ, cj (g^i) A ≤ S.ballOne x)
    (comm : ∀ i j : ℕ, i ≠ j → cj (g^i) A ≤ centralizer (cj (g^j) A : Set S.H)) :
    Group.IsSolvable A :=
  (Group.isSolvable_def A).mpr ⟨3,S.row_third x A g inside comm⟩

end Series

theorem section_four (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧
      (∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k) ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧
        ∀ (x : Node d) (A : Subgroup S.H) (g : S.H),
          (∀ i : ℕ, cj (g^i) A ≤ S.ballOne x) →
          (∀ i j : ℕ, i ≠ j → cj (g^i) A ≤ centralizer (cj (g^j) A : Set S.H)) →
          Group.IsSolvable A := by
  obtain ⟨d,h,b,k,f,m,c,S,r⟩ := section_three bad
  exact ⟨d,h,b,k,f,m,c,S,r,S.no_row⟩

end
end PSV

