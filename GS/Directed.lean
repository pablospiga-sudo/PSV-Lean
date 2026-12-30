module

public import GS.LineMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

variable {x y z : Node d}

lemma moving_index {G : Type u} [Group G] [MulAction G (Node d)] (g : G) (x y : Node d) :
    subdeg G (g • x) (g • y) = subdeg G x y := by
  unfold subdeg
  rw [← cj_stab,← cj_stab]
  exact relIndex_map_map_of_injective _ _ (f:=(MulAut.conj g).toMonoidHom) (MulAut.conj g).injective

lemma orbit_card (G : Type u) [Group G] [MulAction G (Node d)] (x y : Node d) :
    subdeg G x y = Nat.card (orbit (stabilizer G x) y) := by
  change (stabilizer (stabilizer G x) y).index = _
  rw [index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer _ _)]

lemma frozen (x y : Node d) : ∀ᶠ n in along, subdeg (S.term n).G x y = subdeg S.H x y := by
  let r := δ x y
  have bx : x ∈ disk x r := by simp [GS.Series.disk]
  have by' : y ∈ disk x r := show δ x y ≤ r from le_rfl
  filter_upwards [S.forward_ball x r,S.back_finite x x (S.disk_fin x r)] with n a b
  rw [orbit_card,orbit_card]
  suffices orbit (stabilizer (S.term n).G x) y = orbit (S.K x) y by rw [this]
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨k,m⟩ := b g.val (mem_stabilizer_iff.mp g.property)
    exact ⟨⟨k,mem_stabilizer_iff.mpr ((m x bx).symm.trans (mem_stabilizer_iff.mp g.property))⟩,
      (m y by').symm⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨g,m⟩ := a k.val k.property
  exact ⟨⟨g,mem_stabilizer_iff.mpr ((m x bx).trans (mem_stabilizer_iff.mp k.property))⟩,m y by'⟩

def lg (k : ℕ) := Real.log (k:ℝ) / Real.log 2
def cost (G : Type u) [Group G] [MulAction G (Node d)] (x y : Node d) := lg (subdeg G x y)
def meter (k : ℕ) (l : Line d) := cost S.H (site l 0) (site l k)

lemma logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma lg_mono {a b : ℕ} (p : 0 < a) (l : a ≤ b) : lg a ≤ lg b :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast l)) logtwo.le

lemma lg_mul {a b : ℕ} (p : 0 < a) (q : 0 < b) : lg (a*b) = lg a + lg b := by
  unfold lg
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

lemma lg_pow (a b : ℕ) : lg (a^b) = b * lg a := by
  unfold lg
  rw [Nat.cast_pow,Real.log_pow,mul_div_assoc]

lemma lg_nonneg (a : ℕ) : 0 ≤ lg a := by
  rcases Nat.eq_zero_or_pos a with e|e
  · simp [lg,e]
  simpa [lg] using lg_mono (Nat.zero_lt_one) e

lemma index_pos (T : Term.{v} d h c) (x y : Node d) : 0 < subdeg T.G x y := by
  let _ := T.D.fin x
  exact Nat.pos_of_ne_zero ri_ne

lemma cost_triangle (T : Term.{v} d h c) (x y z : Node d) :
    cost T.G x z ≤ cost T.G x y + cost T.G y z := by
  have b := lg_mono (index_pos T _ _) (T.D.subdeg_triangle x y z)
  rwa [lg_mul (index_pos T _ _) (index_pos T _ _)] at b

lemma triangle_limit (x y z : Node d) :
    cost S.H x z ≤ cost S.H x y + cost S.H y z := by
  obtain ⟨n,a,b,c⟩ := ((frozen S x y).and ((frozen S y z).and (frozen S x z))).exists
  unfold cost;rw [← a,← b,← c]
  exact cost_triangle _ _ _ _

lemma meter_cont (k : ℕ) : Continuous (meter S k) := by
  let f (z : Pt (Node d) × Pt (Node d)) := cost S.H z.1 z.2
  have h := (continuous_of_discreteTopology (f:=f)).comp ((coord (d:=d) 0).prodMk (coord (d:=d) k))
  exact h

end PathLaw
end
end GS
