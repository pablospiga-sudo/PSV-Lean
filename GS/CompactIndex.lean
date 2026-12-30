module

public import GS.SectionNine

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section

namespace PathLaw
variable {G : Type v} [Group G] {K A B R U : Subgroup G}

def toll (U K : Subgroup G) := lg (U.relIndex K)

lemma same_quotient (h : A ≤ B) (e : (B : Set G) ⊆ (A : Set G) * (U : Set G)) :
    U.relIndex B = U.relIndex A := by
  let f := quotientSubgroupOfEmbeddingOfLE U h
  have t : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨a,m,u,n,p⟩ := Set.mem_mul.mp (e x.property)
      refine ⟨QuotientGroup.mk (⟨a,m⟩ : A),?_⟩
      change QuotientGroup.mk (s:=U.subgroupOf B) (⟨a,h m⟩ : B) = QuotientGroup.mk x
      apply QuotientGroup.eq.mpr
      change a⁻¹*x.val ∈ U
      rw [← p,inv_mul_cancel_left]
      exact n
  exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective,t⟩)).symm

lemma toll_ne (p : U.relIndex K ≠ 0) (e : A ≤ K) : U.relIndex A ≠ 0 :=
  mt (relIndex_eq_zero_of_le_right e) p

lemma toll_mono (e : A ≤ B) (p : U.relIndex B ≠ 0) : toll U A ≤ toll U B :=
  lg_mono (Nat.pos_of_ne_zero (toll_ne p e)) (relIndex_le_of_le_right e p)

lemma toll_chain (p : U.relIndex R ≠ 0) (q : B.relIndex R ≠ 0) :
    toll (U ⊓ B) R = toll B R + toll U (B ⊓ R) := by
  unfold toll
  rw [← relIndex_inf_mul_relIndex,lg_mul (Nat.pos_of_ne_zero (toll_ne p inf_le_right))
    (Nat.pos_of_ne_zero q),add_comm]

lemma toll_comparison (e : A ≤ B) (r : R ≤ K) (p : A.relIndex K ≠ 0) :
    toll B K - toll B R ≤ toll A K - toll A R := by
  have q : B.relIndex K ≠ 0 := mt (relIndex_eq_zero_of_le_left e) p
  have l := toll_chain p q
  have m := toll_chain (toll_ne p r) (toll_ne q r)
  rw [inf_eq_left.mpr e] at l m
  have f := toll_mono (inf_le_inf_left B r) (toll_ne p (show B ⊓ K ≤ K from inf_le_right))
  linarith

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
omit [T2Space G] in
lemma compact_index (k : IsCompact (K : Set G)) (u : IsOpen (U : Set G)) :
    U.relIndex K ≠ 0 := by
  let _ := isCompact_iff_compactSpace.mp k
  let _ : (U.subgroupOf K).FiniteIndex := finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ (u.preimage continuous_subtypeVal))
  exact index_ne_zero

lemma stable_index {V : ℕ → Subgroup G} (c : ∀ i, IsCompact (V i : Set G))
    (m : Antitone V) (u : IsOpen (U : Set G)) :
    ∀ᶠ n in atTop, U.relIndex (V n) = U.relIndex (⨅ i, V i) := by
  let R := ⨅ i, V i
  let D := (R : Set G) * (U : Set G)
  have f : ∃ n, (V n : Set G) ⊆ D := by
    by_contra! h
    let W (i : ℕ) := (V i : Set G) ∩ Dᶜ
    have cl : IsClosed Dᶜ := u.mul_left.isClosed_compl
    have b (i : ℕ) : (W i).Nonempty := by
      obtain ⟨x,e,t⟩ := Set.not_subset.mp (h i)
      exact ⟨x,e,t⟩
    obtain ⟨x,a⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed W
      (fun i => fun _ p => ⟨m (Nat.le_succ i) p.1,p.2⟩) b
      ((c 0).inter_right cl) (fun i => (c i).isClosed.inter cl)
    have t := Set.mem_iInter.mp a
    exact (t 0).2 (Set.mem_mul.mpr ⟨x,Subgroup.mem_iInf.mpr fun i => (t i).1,1,U.one_mem,mul_one _⟩)
  obtain ⟨n,b⟩ := f
  exact (eventually_ge_atTop n).mono fun i e =>
    same_quotient (iInf_le _ _) (fun _ h => b (m e h))

end PathLaw
end
end GS
