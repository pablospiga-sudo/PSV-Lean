module

public import PSV.LineMeasure

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample

def center (j : ℤ) (R : Node d → S.H) (h : ∀ l : Line d, R (site l j) • site l j = root d)
    (l : Line d) : Line d :=
  ⟨fun i => R (site l j) • site l (i+j),by
    change R (site l j) • site l (0+j) = root d
    rw [zero_add,h],fun a b =>
      (S.tree_distance _ (R (site l j)) _).trans ((site_dist l _ _).trans
        (by rw [add_sub_add_right_eq_sub]))⟩

lemma centered (j : ℤ) (R : Node d → S.H) (h) : Continuous (center S j R h) := by
  refine Continuous.subtype_mk (f:=fun l : Line d => (center S j R h l).val) ?_ _
  apply continuous_pi
  intro i
  let F (z : Pt (Node d) × Pt (Node d)) : Pt (Node d) := R z.1 • (show Node d from z.2)
  exact (continuous_of_discreteTopology (f:=F)).comp
    ((coord (d:=d) j).prodMk (coord (i+j)))

def spin (g : S.K (root d)) := center S 0 (fun _ => g.val)
  fun l => by rw [site_zero];exact mem_stabilizer_iff.mp g.property

lemma spin_site (g : S.K (root d)) (l : Line d) (i : ℤ) :
    site (spin S g l) i = g.val • site l i := by
  change g.val • site l (i+0) = _
  rw [add_zero]

lemma reversal : ∃ R : Node d → S.H, Flip R := by
  classical
  have t (y : Node d) : ∃ g : S.H, (tree d).Adj o y → g • o = y ∧ g • y = o := by
    by_cases h : (tree d).Adj o y
    · obtain ⟨g,b⟩ := S.H_arc h h.symm
      exact ⟨g,fun _ => b⟩
    exact ⟨1,fun e => (h e).elim⟩
  exact ⟨fun y => (t y).choose,fun y => (t y).choose_spec⟩

variable {R : Node d → S.H} (r : Flip R)

def forward := center S 1 R fun l => (r _ (site_adj l 1 rfl)).2
def backward := center S (-1) (fun y => (R y)⁻¹)
  fun l => inv_smul_eq_iff.mpr (r _ (site_adj l (-1) rfl)).1.symm

lemma forward_site (l : Line d) (j : ℤ) :
    site (forward S r l) j = R (site l 1) • site l (j+1) := rfl
lemma backward_site (l : Line d) (j : ℤ) :
    site (backward S r l) j = (R (site l (-1)))⁻¹ • site l (j+ -1) := rfl

lemma undo : Function.LeftInverse (backward S r) (forward S r) := by
  intro l
  apply Subtype.ext;funext i
  change site _ i = site l i
  rw [backward_site,forward_site,forward_site,neg_add_cancel,site_zero,
    (r _ (site_adj l 1 rfl)).1,add_assoc,neg_add_cancel,add_zero,inv_smul_smul]

end PathLaw
end
end PSV
