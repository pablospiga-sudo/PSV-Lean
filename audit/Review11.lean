import PSV

/-!
Downstream statement checks. These examples use the public API as an external
reader would. They introduce no theorem into the PSV development.
-/

open PSV PSV.PathLaw SimpleGraph Subgroup MulAction MeasureTheory
open scoped ENNReal
namespace Review11
universe u v
variable {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c)
variable {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

include L in
theorem recurrence_at_fixed_depth :
    ∀ᵐ l ∂(μ : Measure _), (tail S l 1).Infinite ∧
      ∀ z ∈ tail S l 1, ∃ t : ℕ, ∀ b : ℤ, ∃ i : ℤ, b ≤ i ∧
        z.val ∈ S.F (site l (-1*i)) t := by
  filter_upwards [section_nine S L] with l p
  exact ⟨p.2,fun z m => (show z ∈ tail S l (-1) from p.1.symm ▸ m)⟩

include L in
theorem null_after_one_rotation (D : Set (Rays d)) (m : MeasurableSet D)
    (n : ((μ : Measure _).prod (haar S)) (apart S ⁻¹' D) = 0) :
    (μ : Measure _) {l : Line d | l.val ∈ D} = 0 := by
  have v : after S μ D = 0 := by
    rw [after,Measure.map_apply (apart_cont S).measurable m,n]
  have w := ray_ac S L v
  rwa [before,Measure.map_apply continuous_subtypeVal.measurable m] at w

include L in
theorem cutoffs :
    ∀ᵐ l ∂(μ : Measure _), ∀ b : ℕ, ∃ j : ℕ,
      (S.upstairsK (site l 1)).relIndex (past S l b (-(j:ℤ)) ⊓ past S l 0 0) =
      (S.upstairsK (site l 1)).relIndex (past S l 0 0) := by
  simpa only [remaining,branches,width_zero,memory] using quantifiers S L

/-- Uniform in the local group. No hypothesis that the graph is finite. -/
theorem semiprimitive_vertex_bound (d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → (∀ x : V, Finite (stabilizer G x)) →
      ∀ (p : Preserves Γ G) (L : Subgroup (Equiv.Perm (Fin d))),
        Locally p L → Semiprimitive L → ∀ x : V, Nat.card (stabilizer G x) ≤ B := by
  obtain ⟨B,hB⟩ := relative_bound.{u,v} d 1 hd Nat.one_pos
  refine ⟨B,?_⟩
  intro V G _ _ _ _ Γ hΓ hf p L loc semi x
  exact hB V G Γ hΓ hf p ⊤ inferInstance inferInstance (by rw [Subgroup.index_top])
    (localPair_top loc semi) x

theorem finite_arc_bound (d : ℕ) (hd : 0 < d) (L : Subgroup (Equiv.Perm (Fin d)))
    (hs : Transitive L ∧ ∀ D ≤ L, Normalizes L D → Transitive D ∨ Semiregular D) :
    ∃ c : ℕ, ∀ (V : Type u) (G : Type v) [Finite V] [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → ∀ p : Preserves Γ G, Locally p L →
      ∀ x y, Γ.Adj x y → Nat.card ↥(stabilizer G x ⊓ stabilizer G y : Subgroup G) ≤ c :=
  sufficiency.{u,v} d hd L hs

end Review11
#print axioms Review11.recurrence_at_fixed_depth
#print axioms Review11.null_after_one_rotation
#print axioms Review11.cutoffs
#print axioms Review11.semiprimitive_vertex_bound
#print axioms Review11.finite_arc_bound
