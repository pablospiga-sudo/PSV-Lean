module

public import GS.CylinderBound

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

include L
lemma closed_bound {D : Set (Rays d)} (u : IsClosed D) {M : ℝ} (hm : 0 < M) :
    M * ((before μ).real D - (2:ℝ)^M * (after S μ).real D) ≤ (2 * constant (cap d) h) := by
  let A (k : ℕ) := {x : Rays d | ∃ y ∈ D, ∀ i : ℤ, i.natAbs ≤ k → x i = y i}
  have w (k : ℕ) : Window k (A k) := by
    intro x y h
    exact ⟨fun ⟨z,m,e⟩ => ⟨z,m,fun i hi => (h i hi).symm.trans (e i hi)⟩,
      fun ⟨z,m,e⟩ => ⟨z,m,fun i hi => (h i hi).trans (e i hi)⟩⟩
  have a : Antitone A := by
    rintro i j h x ⟨z,b,e⟩
    exact ⟨z,b,fun t m => e t (m.trans h)⟩
  have eq : ⋂ k, A k = D := by
    ext x;rw [Set.mem_iInter]
    refine ⟨fun v => ?_,fun m k => ⟨x,m,fun _ _ => rfl⟩⟩
    choose y m e using v
    apply u.mem_of_tendsto (f:=y) (x:=x) (b:=atTop) _ (Eventually.of_forall m)
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop i.natAbs).mono fun k hi => e k i hi)
  have lim (ν : Measure (Rays d)) [IsFiniteMeasure ν] :
      Tendsto (fun k => ν.real (A k)) atTop (𝓝 (ν.real D)) := by
    have t := tendsto_measure_iInter_atTop (μ:=ν)
      (fun i => (window_clopen (w i)).2.measurableSet.nullMeasurableSet) a ⟨0,measure_ne_top _ _⟩
    rw [eq] at t
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  exact le_of_tendsto (((lim (before μ)).sub ((lim (after S μ)).const_mul ((2:ℝ)^M))).const_mul M)
    (Eventually.of_forall fun i => cylinder_bound S L (w i) hm)

/-- For real cutoffs. The single mover removes the generator multiplier in the exponent. -/
theorem domination {D : Set (Rays d)} (u : MeasurableSet D) {M : ℝ} (hm : 0 < M) :
    (before μ).real D ≤ (2:ℝ)^M * (after S μ).real D + (2 * constant (cap d) h) / M := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K,b,c,m⟩ := u.exists_isClosed_lt_add (measure_ne_top (before μ) _)
    (ENNReal.ofReal_ne_zero_iff.mpr he)
  have a := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mpr m.le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le] at a
  apply a.trans
  apply add_le_add_left
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (measureReal_mono b) (by positivity)) _) hm.le).trans (closed_bound S L c hm)

theorem ray_ac : before μ ≪ after S μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro D m hz
  rw [← measureReal_eq_zero_iff] at hz ⊢
  apply le_antisymm _ measureReal_nonneg
  apply eliminate_cost (C:=(2 * constant (cap d) h))
  intro k
  rcases Nat.eq_zero_or_pos k with rfl|p
  · simp
  have v : (0:ℝ) < k := by exact_mod_cast p
  have e := domination S L m v
  rw [hz,mul_zero,zero_add] at e
  rw [mul_comm]
  exact (le_div_iff₀ v).mp e

end PathLaw
end
end GS
