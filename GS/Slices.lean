module

public import GS.Speed
public import GS.Boundary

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

variable {T : Term.{v} d h c}

lemma telescope (p : Sample T 0) (k : ℕ) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hk : k ≤ T.r+1)
    (full : ∀ i, i+k ≤ T.r → height p (i+k)-height p i ≤ u i) :
    k * height p T.r - 2 * (k:ℝ)^2 * lg (cap d) ≤ ∑ i ∈ Finset.range (T.r+1), u i := by
  let N := T.r+1
  let f (i) := height p (i+k)-height p i
  have b : ∑ i ∈ Finset.range k, height p i ≤ k * (k * lg (cap d)) := by
    have e (i) (m : i ∈ Finset.range k) : height p i ≤ k * lg (cap d) :=
      (initial_cost p i).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.mem_range.mp m).le) (lg_nonneg _))
    simpa using Finset.sum_le_sum e
  have endeq : (∑ i ∈ Finset.range N, f i) =
      k * height p T.r - ∑ i ∈ Finset.range k, height p i := by
    have eq (i : ℕ) : height p (N+i) = height p T.r := by
      unfold height
      rw [p.stop _ (by unfold N;omega : T.r ≤ N+i)]
    unfold f
    rw [shift_total]
    simp [eq]
  have early : ∑ i ∈ Finset.range (N-k), (f i-u i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have h := Finset.mem_range.mp hi
    exact sub_nonpos.mpr (full i (by unfold N at h;omega))
  have late' : ∑ i ∈ Finset.Ico (N-k) N, (f i-u i) ≤ k * (k*lg (cap d)) := by
    have e (i) (_ : i ∈ Finset.Ico (N-k) N) : f i-u i ≤ k*lg (cap d) :=
      (sub_le_self _ (hu i)).trans (interval p i k)
    simpa [Nat.sub_sub_self (show k ≤ N from hk)] using Finset.sum_le_sum e
  have j := add_le_add early late'
  rw [Finset.sum_range_add_sum_Ico _ (Nat.sub_le _ _),Finset.sum_sub_distrib,endeq] at j
  change _ ≤ ∑ i ∈ Finset.range N, u i
  linarith

def reading (n k : ℕ) (p : Sample (S.term n) 0) (i : ℕ) :=
  if hi : i ≤ (S.term n).r then meter S k ((bring _ hi p).line S hi) else 0

lemma live (k : ℕ) : ∀ᶠ n in along, ∀ p : Sample (S.term n) 0, ∀ i, i+k ≤ (S.term n).r →
    height p (i+k)-height p i ≤ reading S n k p i := by
  have b := eventually_all.mpr fun i : Bool =>
    (eventually_all_finite (S.disk_fin (anchorAt d i) k)).mpr fun z _ => frozen S (anchorAt d i) z
  filter_upwards [b] with n a
  intro p i u
  have hi : i ≤ (S.term n).r := by omega
  let q := bring _ hi p
  let l := q.line S hi
  have eq : site l k = q.path (i+k) := by
    rw [show l = q.line S hi from rfl,Sample.read S q hi k (by omega) (by omega)]
    congr 1
  have v₀ : site l 0 = here d c i := line_zero S _ _
  have v : site l k ∈ disk (here d c i) k := by
    rw [← v₀]
    exact (site_root l k).le.trans (by simp)
  have f := a (parity c.1 i) _ v
  obtain ⟨g,t⟩ := brought p hi
  have w : g • p.path i = here d c i := (t i).symm.trans q.anchor
  rw [reading,dite_eq_left hi]
  change _ ≤ lg (subdeg S.H (site l 0) (site l k))
  change subdeg _ (here d c i) (site l k) = subdeg _ (here d c i) (site l k) at f
  rw [v₀,← f,eq,show q.path (i+k) = _ from t (i+k),← w,moving_index]
  exact sub_le_iff_le_add'.mpr (cost_triangle (S.term n) _ _ _)

lemma total (k : ℕ) :
    ∀ᶠ n in along, ∀ p : Sample (S.term n) 0,
      k * ((((S.term n).r+1 : ℕ) : ℝ) / slope d - loss d h) - 2 * (k:ℝ)^2 * lg (cap d) ≤
        ∑ i ∈ Finset.range ((S.term n).r+1), reading S n k p i := by
  filter_upwards [live S k,late k] with n v h
  have r := (S.big n).1
  intro p
  have e := critical_cost p (valency S) S.prime (by omega)
  apply (sub_le_sub (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)) le_rfl).trans
  exact telescope p k (reading S n k p) (by
    intro i;unfold reading;split
    · exact lg_nonneg _
    · exact le_rfl) (by omega) (v p)
end PathLaw
end
end GS
