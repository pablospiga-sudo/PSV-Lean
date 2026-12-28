module

public import PSV.LineTopology
public import PSV.Averages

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
abbrev Seed (n : ℕ) := Fin ((S.term n).r+1) × Sample (S.term n) 0

instance seedsFinite (n : ℕ) : Finite (Sample (S.term n) 0) := Sample.finite S _ (Nat.zero_le _)
instance seedsExist (n : ℕ) : Nonempty (Sample (S.term n) 0) :=
  exists_sample _ ((Nat.succ_le_succ (Nat.zero_le (n+1))).trans (S.big n).1) S.prime _

def draw (n : ℕ) (u : Seed S n) : Line d :=
  (bring _ (Nat.le_of_lt_succ u.1.isLt) u.2).line S (Nat.le_of_lt_succ u.1.isLt)

def trials (n : ℕ) := empirical (draw S n)

theorem converge : ∃ μ : ProbabilityMeasure (Line d), Tendsto (trials S) along (𝓝 μ) := by
  let _ := compact S
  obtain ⟨μ,_,h⟩ := isCompact_univ.ultrafilter_le_nhds (largeU.map (trials S)) (by simp)
  exact ⟨μ,h⟩

def row (n : ℕ) (f : Line d → ℝ) (i : ℕ) :=
  if hi : i ≤ (S.term n).r then
    avg fun p : Sample (S.term n) 0 => f ((bring _ hi p).line S hi)
  else 0

lemma row_at (f : Line d → ℝ) (hi : i ≤ (S.term n).r) [Finite (Sample (S.term n) i)] :
    row S n f i = avg fun p : Sample (S.term n) i => f (p.line S hi) := by
  rw [row,dite_eq_left hi]
  exact reindex (bring _ hi) (fun p => f (p.line S hi))

lemma row_bound (f : Line d → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ l, |f l| ≤ C) (n i : ℕ) :
    |row S n f i| ≤ C := by
  unfold row;split
  · have u := avg_error (I:=Sample (S.term n) 0) (g:=fun _ => 0)
      (f:=fun p => f ((bring _ ‹i ≤ _› p).line S ‹i ≤ _›)) (a:=C)
      (fun p => by rw [sub_zero]; exact hf _)
    rwa [avg_const,sub_zero] at u
  rwa [abs_zero]

lemma row_sum (f : Line d → ℝ) (n : ℕ) :
    (∫ l, f l ∂(trials S n : Measure (Line d))) =
      (∑ i ∈ Finset.range ((S.term n).r+1), row S n f i) / (((S.term n).r+1 : ℕ) : ℝ) := by
  rw [trials,empirical_integral,avg_pair,← avg_range]
  congr 1;funext i
  rw [row,dite_eq_left (Nat.le_of_lt_succ i.isLt)]
  rfl

lemma lengths : Tendsto (fun n => (((S.term n).r+1 : ℕ) : ℝ)) along atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [late b] with i hi
  have := (S.big i).1
  change b ≤ (S.term i).r+1
  omega

end PathLaw
end
end PSV
