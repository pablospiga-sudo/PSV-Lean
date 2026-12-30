module

public import GS.Cocompact

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}

lemma conjugates_finite [U.FiniteIndex] (h : U ≤ normalizer (A : Set G)) :
    (Set.range fun g => cj g A).Finite := by
  let r (a : G ⧸ U) := Quotient.out a
  apply (Set.finite_range fun a => cj (r a) A).subset
  rintro _ ⟨g,rfl⟩
  let a : G ⧸ U := g
  have v : (r a)⁻¹*g ∈ U := QuotientGroup.eq.mp (show (↑(r a) : G ⧸ U) = ↑g from Quotient.out_eq a)
  have e := cj_id (h v)
  have p := congrArg (cj (r a)) e
  rw [← cj_mul,mul_inv_cancel_left] at p
  exact ⟨a,p.symm⟩

lemma all_norm [A.Normal] (g : G) : g ∈ normalizer (A : Set G) :=
  (show (⊤ : Subgroup G) ≤ normalizer (A : Set G) from le_normalizer_of_normal)
    (show g ∈ ⊤ from trivial)

lemma normal_of_all (m : ∀ g : G, g ∈ normalizer (A : Set G)) : A.Normal :=
  ⟨fun _ h g => (mem_normalizer_iff.mp (m g) _).mp h⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma compact_conj (k : IsCompact (A : Set G)) (g : G) : IsCompact (cj g A : Set G) :=
  k.image ((continuous_const.mul continuous_id).mul_const _)

lemma finite_core [U.FiniteIndex] (o : IsOpen (U : Set G)) :
    IsOpen (U.normalCore : Set G) :=
  U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o))

lemma envelope [T2Space G] [U.FiniteIndex] (o : IsOpen (U : Set G)) (m : Inside U A)
    (k : IsCompact (A : Set G)) (l : ¬ Thin A) :
    ∃ B : Subgroup G, B.Normal ∧ B ≠ ⊥ ∧ IsCompact (B : Set G) := by
  let D := A ⊓ U.normalCore
  let T := Set.range fun g => cj g D
  have j : Inside U.normalCore D :=
    ⟨inf_le_right,fun _ h => norm_inf (m.2 (U.normalCore_le h)) (le_normalizer h)⟩
  have f : T.Finite := conjugates_finite j.2
  have n : (⊤ : Subgroup G) ≤ normalizer ((sSup T : Subgroup G) : Set G) := by
    apply norm_family
    rintro a _ _ ⟨g,rfl⟩
    exact ⟨a*g,cj_mul _ _ _⟩
  obtain ⟨x,hx,nx,p⟩ := kill_thin l (near_open (finite_core o))
  refine ⟨sSup T,normal_of_all (fun _ => n trivial),?_,finite_compact_sup (U := U.normalCore) f ?_⟩
  · have h : x ∈ sSup T := le_sSup (show D ∈ T from ⟨1,cj_one _⟩) ⟨hx,p⟩
    exact fun e => nx (Subgroup.mem_bot.mp (e ▸ h))
  rintro _ ⟨g,rfl⟩
  exact ⟨j.move (all_norm g),compact_conj (A := D)
    (k.inter_right (U.normalCore.isClosed_of_isOpen (finite_core o))) _⟩

namespace Series
variable {d : Degrees} {h : ℕ} {c : PairCode d} (S : Series.{v} d h c)

theorem compact_quotient (N : Subgroup S.Bar) [N.Normal] (ne : N ≠ ⊥) :
    CompactSpace (S.Bar ⧸ N) := by
  obtain ⟨T,k,m⟩ := S.bar_cocompact N ne
  have e : (QuotientGroup.mk : S.Bar → S.Bar ⧸ N) '' T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨a,b,c⟩ := m g
    exact ⟨a,b,QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv];exact c)⟩
  exact isCompact_univ_iff.mp (e ▸ k.image (QuotientGroup.continuous_mk (N := N)))

theorem no_compact_normal (N : Subgroup S.Bar) [N.Normal] (c : IsCompact (N : Set S.Bar)) :
    N = ⊥ := by
  by_contra ne
  obtain ⟨T,k,m⟩ := S.bar_cocompact N ne
  apply S.bar_noncompact
  have e : (N : Set S.Bar) * T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨a,b,h⟩ := m g
    exact ⟨_,N.inv_mem h,a,b,by simp [mul_assoc]⟩
  exact e ▸ c.mul k

theorem finite_index_obstruction {V A : Subgroup S.Bar} [V.FiniteIndex]
    (o : IsOpen (V : Set S.Bar)) (n : Inside V A) (k : IsCompact (A : Set S.Bar)) :
    A = ⊥ := by
  by_contra ne
  obtain ⟨B,h,b,c⟩ := envelope o n k (S.bar_large (inside_open n o) ne)
  exact b (S.no_compact_normal B c)

end Series
end
end GS
