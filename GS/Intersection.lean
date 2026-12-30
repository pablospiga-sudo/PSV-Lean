module

public import GS.SectionSix

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

lemma map_large_cut {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {J : Type v} [Group J] {f : G →* J} {A V : Subgroup G} (k : IsCompact (A : Set G))
    (l : Infinite (A.map f)) (o : IsOpen (V : Set G)) : Infinite ((A ⊓ V).map f) := by
  by_contra! h
  obtain ⟨t,m,r⟩ := compact_cover k (near_open o)
  apply l.not_finite
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range (fun b : t × ((A ⊓ V).map f) => f b.1.val*b.2.val)).subset
  rintro _ ⟨g,n,rfl⟩
  obtain ⟨a,u,w⟩ := r g n
  exact ⟨(⟨a,u⟩,⟨f (a⁻¹*g),a⁻¹*g,⟨A.mul_mem (A.inv_mem (m a u)) n,w⟩,rfl⟩),by simp⟩

namespace Series
variable {d : Degrees} {h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

structure Substantial (A : Subgroup S.HH) : Prop where
  compact : IsCompact (A : Set S.HH)
  localN : LocN A
  large : Infinite (A.map S.rho)

namespace Substantial
variable {S} {A B : Subgroup S.HH}
theorem cut (p : S.Substantial A) {V : Subgroup S.HH} (o : IsOpen (V : Set S.HH)) :
    S.Substantial (A ⊓ V) :=
  ⟨p.compact.inter_right (V.isClosed_of_isOpen o),p.localN.inf (open_loc o),
    map_large_cut p.compact p.large o⟩

theorem conjugate (p : S.Substantial A) (g : S.HH) : S.Substantial (cj g A) := by
  refine ⟨compact_conj p.compact g,p.localN.conj g,?_⟩
  by_contra! l
  apply p.large.not_finite
  apply Set.finite_coe_iff.mpr
  apply ((Set.finite_coe_iff.mp l).image (fun x => (S.rho g)⁻¹*x*S.rho g)).subset
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,⟨_,cj_in g h,rfl⟩,by simp [mul_assoc]⟩

theorem inter (p : S.Substantial A) (q : S.Substantial B) (no : S.Incompatible) :
    S.Substantial (A ⊓ B) := by
  refine ⟨p.compact.inter_right q.compact.isClosed,p.localN.inf q.localN,?_⟩
  by_contra! f
  let U := S.B (root d) 1
  let V := (normalizer (A : Set S.HH) ⊓ normalizer (B : Set S.HH)) ⊓ U.comap S.rho
  have o : IsOpen (V : Set S.HH) :=
    ((LocN.iff_open.mp p.localN).inter (LocN.iff_open.mp q.localN)).inter
      ((S.Bopen _ _).2.preimage S.rho_cont)
  have a := p.cut o
  have b := q.cut o
  let J := ((A ⊓ B) ⊓ V).map S.rho
  have i : (J : Set S.H).Finite := (Set.finite_coe_iff.mp f).subset (Subgroup.map_mono inf_le_left)
  have j : LocN J := ((p.localN.inf q.localN).inf (open_loc o)).image S.rho_open
  have le : J ≤ U := by
    rintro _ ⟨g,h,rfl⟩
    exact h.2.2
  have z : J = ⊥ := eq_bot_iff.mpr ((le_inf le (thin_quiet j (finite_thin i))).trans_eq (S.delta_B _))
  apply no _ _ (a.compact.image S.rho_cont) (b.compact.image S.rho_cont)
    (a.localN.image S.rho_open) (b.localN.image S.rho_open) a.large b.large
  rintro _ ⟨g,m,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨h,n,rfl⟩
  have c : S.rho ⁅h,g⁆ ∈ J := ⟨_,⟨⟨comm_of_norm n.2.1.1 m.1,comm_in n.1 m.2.1.2⟩,
    comm_of_norm (le_normalizer n.2) m.2⟩,rfl⟩
  rwa [z,Subgroup.mem_bot,map_commutatorElement,commutatorElement_eq_one_iff_commute] at c

theorem many (p : S.Substantial A) (no : S.Incompatible)
    {I : Type u} [Finite I] (g : I → S.HH) :
    ∃ B, S.Substantial B ∧ ∀ i, B ≤ cj (g i) A := by
  classical
  suffices ∀ T : Set I, T.Finite → ∃ B, S.Substantial B ∧ ∀ i ∈ T, B ≤ cj (g i) A by
    obtain ⟨B,h,w⟩ := this _ (Set.finite_univ (α := I))
    exact ⟨B,h,fun i => w i trivial⟩
  intro T f
  induction T,f using Set.Finite.induction_on with
  | empty => exact ⟨A,p,by simp⟩
  | @insert i T _ _ ih =>
    obtain ⟨B,h,w⟩ := ih
    refine ⟨_,h.inter (p.conjugate (g i)) no,?_⟩
    rintro k (rfl|l)
    · exact inf_le_right
    exact inf_le_left.trans (w _ l)
end Substantial
end Series

end
end GS
