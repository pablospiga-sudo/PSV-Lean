module

public import GS.Occurrences

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

/-- The depth precedes the quantifier over sites. -/
def tailSet (v : ℤ → Node d) (ε : ℤ) : Set S.D :=
  {z | ∃ t : ℕ, ∀ b : ℤ, ∃ i : ℤ, b ≤ i ∧ hit S t (v (ε*i)) z}

def tail (l : Line d) (ε : ℤ) := tailSet S (site l) ε

lemma tail_meas {X : Type w} [MeasurableSpace X] {v : X → ℤ → Node d}
    (m : ∀ i t (z : S.D), MeasurableSet {x | hit S t (v x i) z})
    (ε : ℤ) (z : S.D) : MeasurableSet {x | z ∈ tailSet S (v x) ε} := by
  apply mex
  intro t
  apply mall
  intro b
  apply mex
  intro i
  rw [Set.ofPred_and];refine MeasurableSet.inter ?_ (m _ _ _)
  by_cases h : b ≤ i <;> simp [h]

lemma in_tail (ε : ℤ) (z : S.D) : MeasurableSet {l : Line d | z ∈ tail S l ε} :=
  tail_meas S (v:=site) (fun i t z => hit_meas S t z i) ε z

lemma frequent_tail {v : ℤ → Node d} {ε : ℤ} {z : S.D}
    (u : ∀ b : ℕ, ∃ i : ℕ, b ≤ i ∧ hit S t (v (ε*i)) z) : z ∈ tailSet S v ε := by
  refine ⟨t,fun b => ?_⟩
  obtain ⟨i,m,h⟩ := u b.toNat
  exact ⟨i,by omega,h⟩

include L
lemma recurring (ε : ℤ) :
    ∀ᵐ l ∂(μ : Measure _), tail S l ε ⊆ tail S l (-ε) := by
  have b : ∀ᵐ l ∂(μ : Measure _), ∀ t i, ∀ᶠ k in atTop, l ∉ Arrival S t ε i k :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr fun i => finite_gaps S L t ε i
  filter_upwards [b] with l u
  rintro z ⟨t,h⟩
  refine ⟨t,fun j => ?_⟩
  by_contra! e
  have low : ∃ a : ℤ, ∀ i, hit S t (site l (ε*i)) z → a ≤ i := by
    refine ⟨-j,fun i hi => ?_⟩
    by_contra! v
    exact e (-i) (by omega) (by simpa using hi)
  obtain ⟨w,_,r⟩ := h 0
  obtain ⟨i,m,f⟩ := Int.exists_least_of_bdd low ⟨w,r⟩
  obtain ⟨k,q⟩ := eventually_atTop.1 (u t i)
  obtain ⟨a,ma,v⟩ := h (i+k)
  exact q (a-i).toNat (by omega) ⟨z,⟨m,fun b g s => (f b s).not_gt g⟩,by
    rw [show i+((a-i).toNat:ℤ) = a by omega];exact v⟩

theorem recurrence :
    ∀ᵐ l ∂(μ : Measure _), tail S l (-1) = tail S l 1 := by
  filter_upwards [recurring S L 1,recurring S L (-1)] with l a b
  exact Set.Subset.antisymm (by simpa using b) a

end PathLaw
end
end GS
