module

public import GS.SectionEight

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

variable {a : S.HH} {l m : Line d} {b : ℤ}

def Carries (a : S.HH) (b : ℤ) (l m : Line d) :=
  ∀ i, site m i = S.rho a • site l (i+b)

def Shift (μ : ProbabilityMeasure (Line d)) (b : ℤ) :=
  ∃ τ : Line d → Line d, MeasurePreserving τ (μ : Measure _) μ ∧ ∀ l, ∃ a : S.HH, Carries S a b l (τ l)

lemma compose_shift {r s : ℤ} (p : Shift S μ r) (q : Shift S μ s) : Shift S μ (r+s) := by
  obtain ⟨f,m,u⟩ := p
  obtain ⟨g,n,v⟩ := q
  refine ⟨f ∘ g,m.comp n,fun l => ?_⟩
  obtain ⟨a,h⟩ := u (g l)
  obtain ⟨b,k⟩ := v l
  exact ⟨a*b,fun i => by rw [Function.comp_apply,h i,k (i+r),map_mul,mul_smul,add_assoc]⟩

include L in
lemma shift (b : ℤ) : Shift S μ b := by
  obtain ⟨R,r⟩ := reversal S
  obtain ⟨m,n⟩ := L.shifts r
  have p : Shift S μ 1 := by
    refine ⟨_,m,fun l => ?_⟩
    obtain ⟨a,h⟩ := S.rho_surj (R (kind l) (site l 1) (ticket l))
    exact ⟨a,fun i => by rw [h,forward_site]⟩
  have q : Shift S μ (-1) := by
    refine ⟨_,n,fun l => ?_⟩
    obtain ⟨a,h⟩ := S.rho_surj ((R (!(kind l)) (ticket l) (site l (-1)))⁻¹)
    exact ⟨a,fun i => by rw [h,backward_site]⟩
  induction b using Int.induction_on with
  | zero => exact ⟨id,MeasurePreserving.id _,fun l => ⟨1,fun i => by simp⟩⟩
  | succ i ih => exact compose_shift S ih p
  | pred i ih => exact compose_shift S ih q

include L in
lemma shifted_mean (b : ℤ) {f g : Line d → ℝ} (hf : Measurable f)
    (e : ∀ l m a, Carries S a b l m → f m = g l) :
    (∫ l, g l ∂(μ : Measure _)) = ∫ l, f l ∂(μ : Measure _) := by
  obtain ⟨τ,p,u⟩ := shift S L b
  have h (l) : f (τ l) = g l := e _ _ _ (u l).choose_spec
  calc
    _ = ∫ l, f (τ l) ∂(μ : Measure _) := by simp_rw [h]
    _ = _ := by rw [← integral_map_of_stronglyMeasurable p.measurable hf.stronglyMeasurable,p.map_eq]

def hit (t : ℕ) (x : Node d) (a : S.D) := a.val ∈ S.F x t

lemma hit_rot (x : Node d) (t : ℕ) (a : S.HH) (z : S.D) :
    hit S t (S.rho a • x) (S.rot a z) ↔ hit S t x z := (S.act_named a.property x t z).1.symm

lemma moved_hit (p : Carries S a b l m) (t : ℕ) (i : ℤ) (z : S.D) :
    hit S t (site m i) (S.rot a z) ↔ hit S t (site l (i+b)) z := by rw [p i,hit_rot]

lemma hit_meas (t : ℕ) (z : S.D) (i : ℤ) :
    MeasurableSet {l : Line d | hit S t (site l i) z} :=
  ((isOpen_discrete {x : Pt (Node d) | hit S t x z}).preimage (coord i)).measurableSet

lemma mex {X : Type u} [MeasurableSpace X] {I : Type v} [Countable I]
    {p : I → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∃ i, p i x} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

lemma mall {X : Type u} [MeasurableSpace X] {I : Type v} [Countable I]
    {p : I → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

lemma mif {X : Type u} [MeasurableSpace X] {p : Prop} {q : X → Prop}
    (h : MeasurableSet {x | q x}) : MeasurableSet {x | p → q x} := by
  by_cases hp : p
  · simpa only [hp,true_implies]
  simp [hp]

end PathLaw
end
end GS
