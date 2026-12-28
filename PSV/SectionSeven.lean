module

public import PSV.SlowGrowth

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

/-- Proposition 7, with the action taken in the simultaneous limit. -/
def FixedFinite := ∀ A : Subgroup S.HH, IsCompact (A : Set S.HH) → LocN A →
    Infinite (A.map S.rho) → Finite {z : S.D | ∀ a ∈ A, a.val.2 z = z}

theorem finite_fixed_elements (no : S.Incompatible) : S.FixedFinite :=
  fun _ k m n => S.fixed_finite no ⟨k,m,n⟩

end Series

theorem section_seven (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧ InductionAt.{u,v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible ∧
        S.FixedFinite := by
  obtain ⟨d,h,b,k,f,m,c,S,r,n,j⟩ := section_six bad
  exact ⟨d,h,b,k,f,m,c,S,r,n,j,S.finite_fixed_elements j⟩

end
end PSV
