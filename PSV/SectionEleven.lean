module

public import PSV.NormalImage

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section

open PathLaw

/-- Last contradiction on the probability space of rooted lines. -/
theorem section_eleven {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c) (hfin : S.FixedFinite)
    {μ : ProbabilityMeasure (Line d)} (L : Law S μ) : False := by
  obtain ⟨l,e,h,b,k,q⟩ := good_line S L
  obtain ⟨g,m,f⟩ := point_mover S l k q
  rw [e] at f
  exact h (too_many_fixed S _ hfin b l m f)

/-- The relative bound of Theorem 1.2. The graph need not be finite. -/
theorem relative_bound : RelativeBound.{u,v} := by
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,S,_,_,_,f,_,L⟩ := section_eight bad
  exact section_eleven S f L

/-- Sufficiency in Theorem 1.1, for the finite graph definition. -/
theorem sufficiency : Sufficiency.{u,v} :=
  sufficiency_of_relative relative_bound

end
end PSV
