import PSV

/-!
Downstream tests.  Keep the index, the two distinct ambient groups, the
quantifiers on the rate, and the change of root visible in the conclusions.
-/
open PSV PSV.PathLaw MeasureTheory Subgroup MulAction
open scoped ENNReal
noncomputable section
namespace Review8
universe u v
variable {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c)

theorem noncommuting (ih : InductionAt.{u,v} d) (A B : Subgroup S.H)
    (a : IsCompact (A : Set S.H)) (b : IsCompact (B : Set S.H))
    (p : IsOpen (normalizer (A : Set S.H) : Set S.H))
    (q : IsOpen (normalizer (B : Set S.H) : Set S.H))
    (i : Infinite A) (j : Infinite B) :
    ∃ x ∈ A, ∃ y ∈ B, x*y ≠ y*x := by
  by_contra! h
  exact S.incompatible ih A B a b (LocN.iff_open.mpr p) (LocN.iff_open.mpr q)
    i j (fun x hx => mem_centralizer_iff.mpr fun y hy => (h x hx y hy).symm)

theorem finite_common_fixed (ih : InductionAt.{u,v} d) (A : Subgroup S.HH)
    (a : IsCompact (A : Set S.HH)) (p : IsOpen (normalizer (A : Set S.HH) : Set S.HH))
    (big : Infinite (A.map S.rho)) :
    Set.Finite {z : S.D | ∀ g ∈ A, g.val.2 z = z} :=
  Set.finite_coe_iff.mp
    (S.finite_fixed_elements (S.incompatible ih) A a (LocN.iff_open.mpr p) big)

theorem single_probability :
    ∃ μ : ProbabilityMeasure (Line d), Stationary S μ 1 ∧ Stationary S μ (-1) ∧
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) / (2 * ((d:ℝ) - 1)) ≤
        ∫ l, Real.log (((stabilizer S.H (site l k)).relIndex
            (stabilizer S.H (site l 0)) : ℕ) : ℝ) / Real.log 2 ∂(μ : Measure (Line d)) := by
  obtain ⟨μ,p⟩ := law S
  refine ⟨μ,p.stationary.1,p.stationary.2,fun k _ => ?_⟩
  have b : 1 ≤ d := (by have := valency S;omega)
  have e : PSV.PathLaw.slope d = 2 * ((d:ℝ)-1) := by simp [PSV.PathLaw.slope,Nat.cast_sub b]
  simp_rw [site_zero,← e]
  exact p.positive k

theorem two_sided_borel_test (j : ℤ) (hj : j = 1 ∨ j = -1)
    (μ : ProbabilityMeasure (Line d)) (h : Law S μ)
    (f w : Line d → ℝ≥0∞) (hf : Measurable f)
    (move : ∀ (l : Line d) (a : S.HH) (v : Line d),
      (∀ i : ℤ, site v i = a.val.1 (site l (i+j))) → w l = f v) :
    (∫⁻ l, w l ∂(μ : Measure _)) = ∫⁻ l, f l ∂(μ : Measure _) :=
  shift_test S h.limit hj f w hf move

#print axioms noncommuting
#print axioms finite_common_fixed
#print axioms single_probability
#print axioms two_sided_borel_test
end Review8
end
