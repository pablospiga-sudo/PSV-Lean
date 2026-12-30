module
public import GS.Recenter
public import GS.Invariance

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample

variable {μ : ProbabilityMeasure (Line d)} (m : Tendsto (trials S) along (𝓝 μ))

lemma rotate_match (g : ends S.H d) : Matching S (spin S g) 0 := by
  intro k
  filter_upwards [S.on_finite g.val (finite_both S k)] with n a
  intro i u v
  have b : agreesOn (disk (here d c i) k) (S.approx g.val n) g.val :=
    fun z h => a z (in_both _ h)
  let t : stabilizer (S.term n).G (here d c i) := ⟨_,mem_stabilizer_iff.mpr
    ((b (here d c i) (by simp [GS.Series.disk])).trans (end_fixed g.property _))⟩
  refine ⟨by omega,by omega,rotate t,fun p => ⟨?_,fun j hj => ?_⟩⟩
  · change ticket (p.line S _) = _
    rw [line_ticket,line_ticket];rfl
  rw [spin_site,Sample.read _ ((rotate t) p) _ _ (by omega) (by omega)]
  change _ = S.approx g.val n • p.path ((i:ℤ)+j).toNat
  have h : i ≤ (S.term n).r := by omega
  rw [← Sample.read S p h j (by omega) (by omega)]
  have l := site_root (p.line S h) j
  rw [line_zero] at l
  exact (b _ (l.le.trans hj)).symm

variable {R : Bool → Node d → Node d → S.H} (r : Flip R)

include r in
lemma finite_flip (k : ℕ) :
    ∀ᶠ n in along, Flip (fun b y t => S.approx (R b y t) n) ∧
      ∀ b y t, (tree d).Adj (anchorAt d b) y → (tree d).Adj (anchorAt d (!b)) t →
        agreesOn (disk (anchorAt d b) (k+1)) (S.approx (R b y t) n) (R b y t) := by
  have b : ∀ᶠ n in along, ∀ b : Bool, ∀ y ∈ (tree d).neighborSet (anchorAt d b),
      ∀ t ∈ (tree d).neighborSet (anchorAt d (!b)),
        agreesOn (disk (anchorAt d b) (k+1)) (S.approx (R b y t) n) (R b y t) :=
    eventually_all.mpr fun b => (eventually_all_finite (S.star_finite _)).mpr fun y _ =>
      (eventually_all_finite (S.star_finite _)).mpr fun t _ => S.on_finite _ (S.disk_fin _ _)
  filter_upwards [b] with n a
  refine ⟨fun b y t e v => ⟨(a b y e t v _ ?_).trans (r _ _ _ e v).1,
    (a b y e t v _ ?_).trans (r _ _ _ e v).2⟩,fun b y t e v => a b y e t v⟩
  · simp [GS.Series.disk]
  exact (dist_eq_one_iff_adj.mpr e).le.trans (by omega)

lemma advance_match : Matching S (forward S r) 1 := by
  intro k
  filter_upwards [finite_flip S r k] with n m
  intro i u v
  have a : i < (S.term n).r := by omega
  refine ⟨a.le,a,advance a m.1,fun p => ?_⟩
  have one : site (p.line S a.le) 1 = p.path (i+1) := by
    rw [Sample.read _ p _ _ (by omega) (by omega),show ((i:ℤ)+1).toNat = i+1 by omega]
  constructor
  · rw [line_ticket S ((advance a m.1) p)]
    exact one
  intro j hj
  rw [forward_site,Sample.read _ ((advance a m.1) p) _ _ (by omega) (by omega)]
  change _ = S.approx (R (parity c.1 i) (p.path (i+1)) p.tag) n • p.path (((i+1:ℕ):ℤ)+j).toNat
  rw [one,line_kind,line_ticket,show (((i+1:ℕ):ℤ)+j).toNat = ((i:ℤ)+(j+1)).toNat by omega,
    ← Sample.read S p a.le (j+1) (by omega) (by omega)]
  have t := site_root (p.line S a.le) (j+1)
  rw [line_zero] at t
  exact (m.2 _ _ _ (p.next a) p.valid _ (t.le.trans (by omega))).symm

include m
theorem spin_invariant (g : ends S.H d) : MeasurePreserving (spin S g) (μ : Measure _) μ :=
  preserve S m (spin_cont S g) (rotate_match S g)

theorem shift_invariant : MeasurePreserving (forward S r) (μ : Measure _) μ :=
  preserve S m (forward_cont S r) (advance_match S r)

theorem reverse_invariant : MeasurePreserving (backward S r) (μ : Measure _) μ := by
  have t := shift_invariant S m r
  have c : Measurable (backward S r) := (backward_cont S r).measurable
  refine ⟨c,?_⟩
  calc
    _ = Measure.map (backward S r) (Measure.map (forward S r) (μ : Measure _)) := by rw [t.map_eq]
    _ = _ := by rw [Measure.map_map c t.measurable,(undo S r).id,Measure.map_id]

end PathLaw
end
end GS
