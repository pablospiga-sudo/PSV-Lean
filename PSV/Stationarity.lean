module

public import PSV.Recenter
public import PSV.Invariance

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d h i n j : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample
variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))

lemma rotate_match (g : S.K (root d)) : Matching S (spin S g) 0 := by
  intro k
  filter_upwards [S.approximates g.val o,S.on_finite g.val (S.disk_fin o k)] with n a b
  let t : stabilizer (S.term n).G o := ⟨_,mem_stabilizer_iff.mpr (a.trans (mem_stabilizer_iff.mp g.property))⟩
  intro i u v
  refine ⟨by omega,by omega,rotate t,fun p j hj => ?_⟩
  rw [spin_site,Sample.read _ ((rotate t) p) _ _ (by omega) (by omega)]
  change _ = S.approx g.val n • p.path ((i:ℤ)+j).toNat
  rw [← Sample.read S p (by omega) j (by omega) (by omega)]
  exact (b _ ((site_root _ j).le.trans hj)).symm

variable {R : Node d → S.H} (r : Flip R)

include r in
lemma finite_flip (k : ℕ) :
    ∀ᶠ n in along, Flip (fun y => S.approx (R y) n) ∧
      ∀ y, (tree d).Adj o y → agreesOn (disk o (k+1)) (S.approx (R y) n) (R y) := by
  have b : ∀ᶠ n in along, ∀ y ∈ (tree d).neighborSet o,
      agreesOn (disk o (k+1)) (S.approx (R y) n) (R y) :=
    (eventually_all_finite (S.star_finite o)).mpr fun y _ => S.on_finite _ (S.disk_fin _ _)
  filter_upwards [b] with n a
  refine ⟨fun y e => ⟨(a y e o ?_).trans (r _ e).1,(a y e y ?_).trans (r _ e).2⟩,a⟩
  · simp [disk]
  exact (dist_eq_one_iff_adj.mpr e).le.trans (by omega)

lemma advance_match : Matching S (forward S r) 1 := by
  intro k
  filter_upwards [finite_flip S r k] with n m
  intro i u v
  have a : i < (S.term n).r := by omega
  refine ⟨a.le,a,advance a m.1,fun p j hj => ?_⟩
  rw [forward_site,Sample.read _ ((advance a m.1) p) _ _ (by omega) (by omega)]
  change _ = S.approx (R (p.path (i+1))) n • p.path (((i+1:ℕ):ℤ)+j).toNat
  have one : site (p.line S a.le) 1 = p.path (i+1) := by
    rw [Sample.read _ p _ _ (by omega) (by omega),show ((i:ℤ)+1).toNat = i+1 by omega]
  rw [one,show (((i+1:ℕ):ℤ)+j).toNat = ((i:ℤ)+(j+1)).toNat by omega,
    ← Sample.read S p a.le (j+1) (by omega) (by omega)]
  exact (m.2 _ (p.next a) _ ((site_root _ (j+1)).le.trans (by omega))).symm

include m
theorem spin_invariant (g : S.K (root d)) : MeasurePreserving (spin S g) (μ : Measure _) μ :=
  preserve S m (centered S _ _ _) (rotate_match S g)

theorem shift_invariant : MeasurePreserving (forward S r) (μ : Measure _) μ :=
  preserve S m (centered S _ _ _) (advance_match S r)

theorem reverse_invariant : MeasurePreserving (backward S r) (μ : Measure _) μ := by
  have t := shift_invariant S m r
  have c : Measurable (backward S r) := (centered S _ _ _).measurable
  refine ⟨c,?_⟩
  calc
    _ = Measure.map (backward S r) (Measure.map (forward S r) (μ : Measure _)) := by rw [t.map_eq]
    _ = _ := by rw [Measure.map_map c t.measurable,(undo S r).id,Measure.map_id]

end PathLaw
end
end PSV
