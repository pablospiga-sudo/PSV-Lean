module

public import PSV.Images
public import PSV.Selection
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Operators
open Module
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]
  {ι : Type w} {A : ι → Subalgebra K R}
variable {V : Type v} [AddCommGroup V] [Module K V]
  {B : ι → Subalgebra K (End K V)}

variable {G : Type z} [Group G] {M N t b : ℕ}

theorem finite_row [Module.Finite K V] (f : ℕ → G →* End K V)
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ u v, Commute (f i u) (f j v))
    (a : G) {qs : List (Factor (D (⊤ : Subalgebra K (MonoidAlgebra K G))))}
    (ha : MonoidAlgebra.of K G a - 1 = (qs.map term).sum)
    (m : 3 ≤ M) (small : (finrank K V)^2 < N^3)
    (large : ∀ i < M*N, t ≤ 2 * b * rk (f i a - 1)) :
    M*t ≤ 2*b * (2 * qs.length * finrank K V) := by
  let idx : Fin M × Fin N → ℕ := fun p => (finProdFinEquiv p).val
  have inj : Function.Injective idx := Fin.val_injective.comp finProdFinEquiv.injective
  let B := images (fun p => f (idx p))
  have cross : Cross B := cross_images fun _ _ h => comm (inj.ne h)
  have size : finrank K (End K V) < N^3 := by
    change finrank K (V →ₗ[K] V) < N^3
    rw [finrank_linearMap,← pow_two]
    exact small
  obtain ⟨r,van⟩ := select cross m size
  let g (i : Fin M) := f (idx (i,r i))
  have upper := image_bound g van a ha
  calc
    M*t = ∑ _ : Fin M, t := by simp
    _ ≤ ∑ i, 2*b * rk (g i a - 1) :=
      Finset.sum_le_sum fun i _ => large _ (finProdFinEquiv (i,r i)).isLt
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ upper

/-- All scales are fixed before the representation is constructed. -/
theorem parameters (b l C D L : ℕ) :
    ∃ M N t : ℕ, 3 ≤ M ∧ 2*(D+(M*N)*L) ≤ t ∧ (C*(t+1))^2 < N^3 ∧
      2*b * (2*l*(C*(t+1))) < M*t := by
  let M := 8*b*l*C+3
  let T := 1+2*(D+M*L)
  let k := C*(T+1)
  let N := k^2+1
  let t := T*N
  have pos : 1 ≤ N := Nat.le_add_left _ _
  have pt : 1 ≤ t := Nat.mul_pos (Nat.le_add_right _ _) pos
  refine ⟨M,N,t,by unfold M; omega,?_,?_,?_⟩
  · have h : D ≤ D*N := Nat.le_mul_of_pos_right D pos
    calc
      _ ≤ 2*(D*N+(M*N)*L) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
      _ ≤ 2*(D*N+(M*N)*L) + N := Nat.le_add_right _ _
      _ = t := by unfold t T; ring
  · calc
      _ ≤ (k*N)^2 := by
        apply Nat.pow_le_pow_left
        rw [show k*N = C*(t+N) by unfold k t; ring]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left pos _)
      _ = k^2*N^2 := by ring
      _ < N*N^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos pos)
      _ = N^3 := by ring
  · calc
      _ ≤ 2*b * (2*l*(C*(t+t))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left pt _)))
      _ = 8*b*l*C*t := by ring
      _ < M*t := Nat.mul_lt_mul_of_pos_right (by unfold M; omega) pt

end Operators
end
end PSV

