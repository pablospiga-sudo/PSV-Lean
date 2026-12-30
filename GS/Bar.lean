module

public import GS.LocalBase

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

abbrev Bar := S.H ⧸ delta S.H
abbrev proj : S.H →* S.Bar := QuotientGroup.mk' _

lemma project_surj : Function.Surjective S.proj := QuotientGroup.mk'_surjective _
lemma project_cont : Continuous S.proj := QuotientGroup.continuous_mk
lemma project_open : IsOpenMap S.proj := QuotientGroup.isOpenMap_coe
lemma project_ker (a : S.H) : S.proj a = 1 ↔ a ∈ delta S.H := QuotientGroup.eq_one_iff _
lemma proj_eq {a b : S.H} : S.proj a = S.proj b ↔ a⁻¹*b ∈ delta S.H := QuotientGroup.eq

lemma delta_thin : Thin (delta S.H) := by
  filter_upwards [near_open (S.Bopen (root d) 1).2] with g m k
  have l : g ∈ S.B (root d) 1 ⊓ delta S.H := ⟨m,k⟩
  rwa [S.delta_B,Subgroup.mem_bot] at l

instance delta_disc : DiscreteTopology (delta S.H) := S.delta_thin.discrete
lemma delta_closed : IsClosed (delta S.H : Set S.H) := Subgroup.isClosed_of_discreteTopology

instance bar_t2 : T2Space S.Bar := by
  let _ : IsClosed (delta S.H : Set S.H) := S.delta_closed
  exact inferInstanceAs (T2Space (S.H ⧸ delta S.H))

lemma delta_K (x : Node d) : ((delta S.H : Set S.H) ∩ S.K x).Finite := by
  have h := (S.Kopen x).1.inter_left S.delta_closed
  exact h.finite ((isDiscrete_iff_discreteTopology.mpr S.delta_disc).mono Set.inter_subset_left)

lemma proj_inj {U : Subgroup S.H} (h : U ⊓ delta S.H = ⊥) : Set.InjOn S.proj (U : Set S.H) := by
  intro a ma b mb e
  have l : a⁻¹*b ∈ U ⊓ delta S.H := ⟨U.mul_mem (U.inv_mem ma) mb,S.proj_eq.mp e⟩
  rwa [h,Subgroup.mem_bot,inv_mul_eq_one] at l

theorem proj_arc (e : (tree d).Adj x y) :
    Set.InjOn S.proj (arcGroup S.smallH x y : Set S.H) := S.proj_inj (S.delta_arc e)

lemma proj_CO {U : Subgroup S.H} (h : CO U) : CO (U.map S.proj) :=
  ⟨h.1.image S.project_cont, S.project_open _ h.2⟩

theorem chart (x : Node d) :
    IsHomeomorph (fun a : S.B x 1 => (⟨S.proj a.val,a.val,a.property,rfl⟩ :
      (S.B x 1).map S.proj)) := by
  let _ : CompactSpace (S.B x 1) := isCompact_iff_compactSpace.mp (S.Bopen x 1).1
  apply isHomeomorph_iff_continuous_bijective.mpr
  refine ⟨(S.project_cont.comp continuous_subtypeVal).subtype_mk _,?_,?_⟩
  · intro a b e
    exact Subtype.ext (S.proj_inj (S.delta_B x) a.property b.property
      (congrArg (fun z : (S.B x 1).map S.proj => z.val) e))
  · rintro ⟨_,a,m,rfl⟩
    exact ⟨⟨a,m⟩,rfl⟩

lemma proj_tend : Tendsto S.proj (𝓝 1) (𝓝 1) :=
  S.project_cont.tendsto' 1 1 (map_one _)

lemma bar_base : COBase S.Bar := by
  intro p h
  obtain ⟨i,m⟩ := S.Bbase (root d) (S.proj_tend.eventually h)
  refine ⟨_,S.proj_CO (S.Bopen (root d) i),?_⟩
  rintro _ ⟨g,u,rfl⟩
  exact m g u

theorem bar_topology : LocallyCompactSpace S.Bar ∧ TotallyDisconnectedSpace S.Bar ∧
    ¬ DiscreteTopology S.Bar := by
  refine ⟨co_lc S.bar_base,co_td S.bar_base,fun d => S.Hlarge ?_⟩
  have m : ∀ᶠ g : S.Bar in 𝓝 1, g = 1 := by rw [nhds_discrete];simp
  exact ((S.proj_tend.eventually m).and S.delta_thin).mono fun _ e _ =>
    e.2 ((S.project_ker _).mp e.1)

theorem bar_quiet : delta S.Bar = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  obtain ⟨a,rfl⟩ := S.project_surj b
  apply (S.project_ker _).mpr
  refine quiet_if_small ?_ S.delta_thin
  filter_upwards [S.proj_tend.eventually (delta_iff.mp hb)] with g m
  rw [← S.project_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr m.symm

lemma bar_large {A : Subgroup S.Bar} (l : LocN A) (n : A ≠ ⊥) : ¬ Thin A :=
  not_thin l (by rw [S.bar_quiet,inf_bot_eq]) n

theorem bar_no_ab {A : Subgroup S.Bar} (l : LocN A) (b : Ab A) : A = ⊥ := by
  let U := S.B (root d) 1
  let J := U ⊓ A.comap S.proj
  have o := S.Bopen (root d) 1
  have a : Ab J := by
    intro g h
    apply mem_centralizer_iff.mpr
    intro k m
    apply S.proj_inj (S.delta_B (root d)) (U.mul_mem m.1 h.1) (U.mul_mem h.1 m.1)
    rw [map_mul,map_mul]
    exact mem_centralizer_iff.mp (b h.2) _ m.2
  have s : Group.IsSolvable J := by
    apply (Group.isSolvable_def _).mpr
    refine ⟨1,commutator_eq_bot_iff_le_centralizer.mpr ?_⟩
    intro g _
    exact mem_centralizer_iff.mpr fun k _ => Subtype.ext
      (mem_centralizer_iff.mp (a g.property) _ k.property)
  have e := S.no_soluble (show J ≤ S.B (root d) 1 from inf_le_left)
    (o.loc.inf (l.comap S.project_cont)) s
  by_contra n
  obtain ⟨_,m,k,g,h,rfl⟩ := kill_thin (S.bar_large l n) (near_open (S.proj_CO o).2)
  have t : g ∈ J := ⟨h,m⟩
  rw [e,Subgroup.mem_bot] at t
  exact k (by rw [t,map_one])
end Series
end
end GS
