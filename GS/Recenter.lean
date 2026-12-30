module
public import GS.LineMeasure

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample

abbrev ends (G : Type u) [Group G] (d : Degrees) [MulAction G (Node d)] :=
  GS.edge G (anchorAt d false) (anchorAt d true)

lemma end_fixed {G : Type u} [Group G] [MulAction G (Node d)] {g : G}
    (m : g ∈ ends G d) (b : Bool) : g • anchorAt d b = anchorAt d b := by
  cases b
  · exact mem_stabilizer_iff.mp m.1
  exact mem_stabilizer_iff.mp m.2

def recenter (j : ℤ) (l : Line d) (g : S.H) (t : Node d) {b : Bool}
    (p : g • site l j = anchorAt d b) (v : (tree d).Adj (anchorAt d (!b)) t) : Line d :=
  assemble (fun i => g • site l (i+j)) t
    (by rw [zero_add,p,Anchored,anchor_eq (positive_anchor S)];exact ⟨rfl,v⟩)
    fun a b => (S.tree_distance _ g _).trans ((site_dist l _ _).trans
      (by rw [add_sub_add_right_eq_sub]))

def spin (g : ends S.H d) (l : Line d) := recenter S 0 l g.val (ticket l)
  (by rw [site_zero];exact end_fixed g.property _) (slot l)

lemma spin_site (g : ends S.H d) (l : Line d) (i : ℤ) :
    site (spin S g l) i = g.val • site l i := by
  change g.val • site l (i+0) = _
  rw [add_zero]

lemma reversal : ∃ R : Bool → Node d → Node d → S.H, Flip R :=
  exists_flip_of S.H_act (positive_anchor S) S.H_trans S.Hstar

variable {R : Bool → Node d → Node d → S.H} (r : Flip R)

def forward (l : Line d) := recenter S 1 l (R (kind l) (site l 1) (ticket l)) (site l 1)
  (r _ _ _ (site_adj l 1 rfl) (slot l)).2 (by rw [Bool.not_not];exact site_adj l 1 rfl)

def backward (l : Line d) := recenter S (-1) l (R (!(kind l)) (ticket l) (site l (-1)))⁻¹
  (site l (-1)) (b := !(kind l))
  (inv_smul_eq_iff.mpr (r _ _ _ (slot l) (by rw [Bool.not_not];exact site_adj l (-1) rfl)).1.symm)
  (by rw [Bool.not_not];exact site_adj l (-1) rfl)

lemma forward_site (l : Line d) (j : ℤ) :
    site (forward S r l) j = R (kind l) (site l 1) (ticket l) • site l (j+1) := rfl
lemma backward_site (l : Line d) (j : ℤ) :
    site (backward S r l) j =
      (R (!(kind l)) (ticket l) (site l (-1)))⁻¹ • site l (j+ -1) := rfl

lemma undo : Function.LeftInverse (backward S r) (forward S r) := by
  intro l
  have t : ticket (forward S r l) = site l 1 := rfl
  have a : site (forward S r l) (-1) = ticket l := by
    rw [forward_site,neg_add_cancel,site_zero]
    exact (r _ _ _ (site_adj l 1 rfl) (slot l)).1
  have b : kind (forward S r l) = !(kind l) := by
    rw [kind,forward_site,zero_add,(r _ _ _ (site_adj l 1 rfl) (slot l)).2,anchor_eq (positive_anchor S)]
  refine line_ext ?_ ?_
  · exact a
  intro i
  rw [backward_site,b,t,a,Bool.not_not,forward_site,add_assoc,neg_add_cancel,add_zero,inv_smul_smul]

lemma cont_line {f : Line d → Line d}
    (h : ∀ l, ∀ᶠ m in 𝓝 l, ticket (f m) = ticket (f l))
    (p : ∀ l i, ∀ᶠ m in 𝓝 l, site (f m) i = site (f l) i) : Continuous f := by
  refine Continuous.subtype_mk (f := fun l => (f l).val) ?_ _
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro l
  unfold ContinuousAt
  rw [nhds_discrete (Pt (Node d)),tendsto_pure]
  cases i with
  | none => exact h l
  | some i => exact p l i

lemma spin_cont (g : ends S.H d) : Continuous (spin S g) := by
  refine cont_line (fun l => (close_near 0 l).mono fun _ m => m.1) ?_
  intro l i
  filter_upwards [close_near i.natAbs l] with m h
  rw [spin_site,spin_site,h.2 i le_rfl]

lemma forward_cont : Continuous (forward S r) := by
  refine cont_line (fun l => (close_near 1 l).mono fun _ m => m.2 1 le_rfl) ?_
  intro l i
  filter_upwards [close_near ((i+1).natAbs+1) l] with m h
  rw [forward_site,forward_site,kind,kind,h.2 0 (by omega),h.2 1 (by omega),h.1,h.2 (i+1) (by omega)]

lemma backward_cont : Continuous (backward S r) := by
  refine cont_line (fun l => (close_near 1 l).mono fun _ m => m.2 (-1) le_rfl) ?_
  intro l i
  filter_upwards [close_near ((i+ -1).natAbs+1) l] with m h
  rw [backward_site,backward_site,kind,kind,h.2 0 (by omega),h.2 (-1) (by omega),h.1,
    h.2 (i+ -1) (by omega)]

end PathLaw
end
end GS
