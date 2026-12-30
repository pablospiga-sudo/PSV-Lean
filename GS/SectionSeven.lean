module

public import GS.SlowGrowth

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

namespace Series
variable {d : Degrees} {h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

/-- Proposition 7, with the action taken in the simultaneous limit. -/
def FixedFinite := ∀ A : Subgroup S.HH, IsCompact (A : Set S.HH) → LocN A →
    Infinite (A.map S.rho) → Finite {z : S.D | ∀ a ∈ A, a.val.2 z = z}

theorem finite_fixed_elements (no : S.Incompatible) : S.FixedFinite :=
  fun _ k m n => S.fixed_finite no ⟨k,m,n⟩

end Series

theorem section_seven (bad : ¬ TreeBound.{v}) :
    ∃ d h, 0 < h ∧ ¬ BoundAt.{v} d h ∧ InductionAt.{v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible ∧
        S.FixedFinite := by
  obtain ⟨d,h,k,f,m,c,S,r,n,j⟩ := section_six bad
  exact ⟨d,h,k,f,m,c,S,r,n,j,S.finite_fixed_elements j⟩

end
end GS
