module

public import PSV.Subdegree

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

def slope (d : ℕ) : ℝ := ((2*(d-1) : ℕ) : ℝ)
def loss (d h : ℕ) := lg d / slope d + lg (rateBase d h + 1)

include S in
lemma slope_pos : 0 < slope d := by
  have b := valency S
  unfold slope
  exact_mod_cast (show 0 < 2*(d-1) by omega)

lemma critical_cost {T : Term.{v} d h c} (p : Sample T 0) (hd : 2 ≤ d) (hp : c.2.2.val.Prime)
    (r : 1 ≤ T.r) :
    (((T.r+1:ℕ):ℝ) / slope d) - loss d h ≤ cost T.G (p.path 0) (p.path T.r) := by
  let _ := Fact.mk hp
  obtain ⟨lo,hi⟩ := T.D.critical_rate T.L r (Subgroup.index_ne_zero) T.idx p.crit
  have pos := index_pos T (p.path 0) (p.path T.r)
  have dp : 0 < d := by omega
  have bp : 0 < slope d := by unfold slope;exact_mod_cast (show 0 < 2*(d-1) by omega)
  have bound := lg_mono (by positivity) (lo.trans (hi.trans (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ (rateBase d h))) _))))
  rw [lg_pow,lg_mul dp (pow_pos (Nat.mul_pos pos (Nat.succ_pos _)) _),lg_pow,
    lg_mul pos (Nat.succ_pos _),show lg 2 = 1 by
      unfold lg;rw [Nat.cast_ofNat,div_self logtwo.ne'],mul_one] at bound
  unfold loss cost
  rw [← sub_sub,← sub_div,sub_le_iff_le_add,div_le_iff₀ bp,mul_comm _ (slope d)]
  unfold slope
  linarith

variable {T : Term.{v} d h c}

def height (p : Sample T 0) (i : ℕ) := cost T.G (p.path 0) (p.path i)

lemma height_step (p : Sample T 0) (i : ℕ) :
    height p (i+1) ≤ height p i + lg d := by
  unfold height
  rcases lt_or_ge i T.r with e|e
  · exact (cost_triangle T _ (p.path i) _).trans (add_le_add le_rfl
      (lg_mono (index_pos T _ _) (T.D.subdegree (p.adj i e))))
  rw [p.stop i e,p.stop (i+1) (by omega)]
  exact le_add_of_nonneg_right (lg_nonneg _)

lemma interval (p : Sample T 0) (i k : ℕ) :
    height p (i+k)-height p i ≤ k * lg d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith [height_step p (i+k)]

lemma initial_cost (p : Sample T 0) (k : ℕ) : height p k ≤ k * lg d := by
  have b : height p 0 = 0 := by
    unfold height cost subdeg
    rw [relIndex_eq_one.mpr le_rfl]
    simp [lg]
  simpa [b] using interval p 0 k
end PathLaw
end
end PSV
