module

public import GS.NormalImage
public import GS.Consequences

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section

open PathLaw

/-- Last contradiction on the probability space of rooted lines. -/
theorem section_eleven {d : Degrees} {h : ℕ} {c : PairCode d} (S : Series.{v} d h c) (hfin : S.FixedFinite)
    {μ : ProbabilityMeasure (Line d)} (L : Law S μ) : False := by
  obtain ⟨l,e,h,b,k,q⟩ := good_line S L
  obtain ⟨g,m,f⟩ := point_mover S l k q
  rw [e] at f
  exact h (too_many_fixed S _ hfin b l m f)

/-- The relative bound on the canonical biregular tree. -/
theorem tree_bound : TreeBound.{v} := by
  by_contra bad
  obtain ⟨_,_,_,_,_,_,S,_,_,_,f,_,L⟩ := section_eight bad
  exact section_eleven S f L

/-- Theorem 1.7, including arbitrary connected graphs. -/
theorem relative_bound (d : Degrees) (hd : ∀ i, 0 < d i) (h : ℕ) (hh : 0 < h) :
    GraphAt.{u,v} d h := graph_of_tree (tree_bound d hd h hh)

/-- Theorem 1.4, with both vertex bounds and the setwise edge bound. -/
theorem semiprimitive : SemiprimitiveBound.{u,v} := semiprimitive_of_tree tree_bound

theorem goldschmidtSims : GoldschmidtSims.{u,v} := primitive_of_semiprimitive semiprimitive

end
end GS
