module

public import PSV.FiniteWitness
public import PSV.BlockFibres
public import PSV.Propagation
public import PSV.SectionEleven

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

theorem finite_pair (e : m%2 = 0) : Witness.{u,v} L (Nat.card (A.C m)) :=
  (A.labels m).witness (σ := A.sigma e) (A.switch_twice e) (A.rigidity e) (A.proper m)

theorem exact_witness (e : m%2 = 0) :
    Witness.{u,v} L (Nat.card A.H * Nat.card A.N ^ (m * Nat.card A.B)) := by
  rw [← A.common_card]
  exact A.finite_pair e

end Failure
end Converse

/-- Section 12. Counterexamples to each candidate bound can be taken finite,
connected and arc-transitive with the prescribed permutation group on every star. -/
theorem section_twelve {d : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
    (t : Transitive L) (s : ¬ Semiprimitive L) (c : ℕ) :
    ∃ n : ℕ, c < n ∧ Converse.Witness.{u,v} L n := by
  obtain ⟨A⟩ := Converse.obstruction t s
  exact ⟨_,A.common_large c,A.finite_pair (by omega)⟩

theorem necessity : Necessity.{u,v} := by
  intro d _ L t gr
  by_contra s
  obtain ⟨c,b⟩ := gr
  obtain ⟨n,h,V,G,_,_,_,_,_,_,Γ,conn,p,loc,_,x,y,a,k⟩ := section_twelve.{u,v} t s c
  exact h.not_ge (k ▸ b V G Γ conn p loc x y a)

/-- Theorem 1.1, with no bound or converse as an input. -/
theorem conjecture : Conjecture.{u,v} := conjecture_of_inputs relative_bound necessity

end
end PSV
