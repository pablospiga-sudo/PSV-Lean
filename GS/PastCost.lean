module

public import GS.Segments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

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

variable (a b j n : ℕ) (l : Line d)

lemma band_near (p q : ℤ) :
    ∀ᶠ m in 𝓝 l, band S m a p q = band S l a p q := by
  filter_upwards [close_near (p.natAbs+q.natAbs) l] with m e
  unfold band
  apply iInf_congr;intro i
  apply iInf_congr;intro h
  rw [e.2 i (by obtain ⟨_,_⟩ := h;omega)]

def recent := band S l b (-(n:ℤ)) (-(j:ℤ)) ⊓ band S l a (-(n:ℤ)) 0
def memory := past S l b (-(j:ℤ)) ⊓ past S l a 0
def nextToll (R : Subgroup S.HH) := toll (width S a (site l 1)) R
def truncated := nextToll S a l (recent S a b j n l)
def increment := nextToll S a l (memory S a b j l)
def ordinary := nextToll S a l (past S l a 0)
def immediate := nextToll S a l (band S l a (-(n:ℤ)) 0)

lemma recent_le : recent S a b j n l ≤ S.upstairsK (site l 0) := by
  have t := (band_in S l a (-(n:ℤ)) 0 0 (by omega) le_rfl).trans (width_le S _ _)
  exact inf_le_right.trans t

lemma memory_le : memory S a b j l ≤ S.upstairsK (site l 0) := by
  have t := (past_in S l a 0 0 le_rfl).trans (width_le S _ _)
  exact inf_le_right.trans t

lemma recent_compact : IsCompact (recent S a b j n l : Set S.HH) :=
  (S.upstairs_open (site l 0)).1.of_isClosed_subset
    ((Subgroup.isClosed_of_isOpen _ (band_open S l b _ _)).inter
      (Subgroup.isClosed_of_isOpen _ (band_open S l a _ _))) (recent_le S a b j n l)

lemma truncated_cont : Continuous (truncated S a b j n) := by
  apply continuous_iff_continuousAt.mpr
  intro l
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [band_near S b l (-(n:ℤ)) (-(j:ℤ)),band_near S a l (-(n:ℤ)) 0,close_near 1 l]
    with m e f w
  unfold truncated nextToll recent
  rw [e,f,w.2 1 (by decide)]

lemma truncation_stable :
    ∀ᶠ n in atTop, truncated S a b j n l = increment S a b j l := by
  have t := stable_index (V:=fun n => recent S a b j n l)
    (fun n => recent_compact S a b j n l)
    (fun _ _ h => inf_le_inf (band_antitone S l b _ h) (band_antitone S l a 0 h))
    (width_co S a (site l 1)).2
  have v : (⨅ n, recent S a b j n l) = memory S a b j l := by
    unfold recent memory
    rw [iInf_inf_eq,← past_eq,← past_eq]
  rw [v] at t
  exact t.mono fun _ e => congrArg lg e

lemma increment_meas : Measurable (increment S a b j) :=
  measurable_of_tendsto_metrizable (fun n => (truncated_cont S a b j n).measurable)
    (tendsto_pi_nhds.mpr fun l => tendsto_nhds_of_eventually_eq (truncation_stable S a b j l))

lemma next_bound {R : Subgroup S.HH} (h : R ≤ S.upstairsK (site l 0)) :
    ‖nextToll S a l R‖ ≤ nextToll S a l (S.upstairsK (site l 0)) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ nextToll S a l R from lg_nonneg _)]
  exact toll_mono h (compact_index (S.upstairs_open (site l 0)).1 (width_co S _ _).2)

lemma cap_int (μ : ProbabilityMeasure (Line d)) :
    Integrable (fun l => nextToll S a l (S.upstairsK (site l 0))) (μ : Measure _) := by
  let _ := compact S
  apply compact_int
  apply continuous_iff_continuousAt.mpr
  intro l
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [close_near 1 l] with m e
  dsimp only [nextToll]
  rw [e.2 0 (by decide),e.2 1 (by decide)]

lemma increment_int (μ : ProbabilityMeasure (Line d)) :
    Integrable (increment S a b j) (μ : Measure _) :=
  (cap_int S a μ).mono' (increment_meas S a b j).aestronglyMeasurable
    (Eventually.of_forall fun l => next_bound S a l (memory_le S a b j l))

lemma flat : increment S a a 0 = ordinary S a := by
  funext l;unfold increment memory;simp only [Nat.cast_zero,neg_zero,inf_idem];rfl

lemma flat_fin : truncated S a a 0 n = immediate S a n := by
  funext l;unfold truncated recent;simp only [Nat.cast_zero,neg_zero,inf_idem];rfl

def beta (μ : ProbabilityMeasure (Line d)) (a : ℕ) := ∫ l, ordinary S a l ∂(μ : Measure _)

lemma approach (μ : ProbabilityMeasure (Line d)) :
    Tendsto (fun n => ∫ l, immediate S a n l ∂(μ : Measure _)) atTop (𝓝 (beta S μ a)) := by
  unfold beta
  simp_rw [← flat,← flat_fin]
  exact tendsto_integral_of_dominated_convergence _ (fun n =>
    (truncated_cont S a a 0 n).aestronglyMeasurable) (cap_int S a μ)
    (fun n => Eventually.of_forall fun l => next_bound S a l (recent_le S a a 0 n l))
    (Eventually.of_forall fun l => tendsto_nhds_of_eventually_eq (truncation_stable S a a 0 l))

end PathLaw
end
end GS
