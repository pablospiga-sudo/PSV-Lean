module

public import GS.Directed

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

def slope (d : Degrees) : ℝ := GS.cost (cap d)
def loss (d : Degrees) (h : ℕ) := lg (cap d) + lg (rateBase (cap d) h + 1)

include S in
lemma slope_pos : 0 < slope d := by
  have b := S.high
  unfold slope
  exact_mod_cast (show 0 < GS.cost (cap d) from Nat.mul_pos (by omega) (by omega))

lemma critical_cost {T : Term.{v} d h c} (p : Sample T 0) (hd : ∀ i, 2 ≤ d i)
    (hp : c.2.2.val.Prime) (r : 2 ≤ T.r) :
    (((T.r+1:ℕ):ℝ) / slope d) - loss d h ≤ cost T.G (p.path 0) (p.path T.r) := by
  let _ := Fact.mk hp
  have lo := T.D.critical_rate (T.full.branch hd) T.L r (Subgroup.index_ne_zero) T.idx p.crit
  have pos := index_pos T (p.path 0) (p.path T.r)
  have dp := (hd false).trans (cap_ge d false)
  have bp : 0 < slope d := by
    unfold slope
    exact_mod_cast (show 0 < GS.cost (cap d) from Nat.mul_pos (by omega) (by omega))
  have bound := lg_mono (by positivity) (lo.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_succ (rateBase (cap d) h)))) _))
  rw [lg_pow,lg_pow,lg_mul (by omega) (Nat.mul_pos pos (Nat.succ_pos _)),
    lg_mul pos (Nat.succ_pos _),show lg 2 = 1 by
      unfold lg;rw [Nat.cast_ofNat,div_self logtwo.ne'],mul_one] at bound
  unfold loss cost
  rw [sub_le_iff_le_add,div_le_iff₀ bp,mul_comm _ (slope d)]
  unfold slope
  linarith

variable {T : Term.{v} d h c}

def height (p : Sample T 0) (i : ℕ) := cost T.G (p.path 0) (p.path i)

lemma height_step (p : Sample T 0) (i : ℕ) :
    height p (i+1) ≤ height p i + lg (cap d) := by
  unfold height
  rcases lt_or_ge i T.r with e|e
  · exact (cost_triangle T _ (p.path i) _).trans (add_le_add le_rfl
      (lg_mono (index_pos T _ _) (T.D.subdegree (p.adj i e))))
  rw [p.stop i e,p.stop (i+1) (by omega)]
  exact le_add_of_nonneg_right (lg_nonneg _)

lemma interval (p : Sample T 0) (i k : ℕ) :
    height p (i+k)-height p i ≤ k * lg (cap d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith [height_step p (i+k)]

lemma initial_cost (p : Sample T 0) (k : ℕ) : height p k ≤ k * lg (cap d) := by
  have b : height p 0 = 0 := by
    unfold height cost subdeg
    rw [relIndex_eq_one.mpr le_rfl]
    simp [lg]
  simpa [b] using interval p 0 k
end PathLaw
end
end GS
