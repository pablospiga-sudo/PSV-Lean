module

public import PSV.Soluble

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]

def COBase (G : Type u) [Group G] [TopologicalSpace G] :=
  ∀ p : G → Prop, (∀ᶠ g in 𝓝 1, p g) → ∃ U : Subgroup G, CO U ∧ ∀ g ∈ U, p g

lemma co_nhds (h : COBase G) (a : G) (s : Set G) (n : s ∈ 𝓝 a) :
    ∃ t ∈ 𝓝 a, t ⊆ s ∧ IsCompact t ∧ IsOpen t := by
  obtain ⟨U,u,f⟩ := h (fun g => a*g ∈ s)
    ((continuous_const.mul continuous_id).tendsto' 1 a (mul_one a) |>.eventually
      (show ∀ᶠ g in 𝓝 a, g ∈ s from n))
  have o := (isOpenMap_mul_left a) _ u.2
  exact ⟨_,o.mem_nhds ⟨1,U.one_mem,mul_one _⟩,Set.image_subset_iff.mpr (fun _ m => f _ m),
    u.1.image (continuous_const.mul continuous_id),o⟩

lemma co_lc (h : COBase G) : LocallyCompactSpace G := by
  constructor
  intro x s m
  obtain ⟨t,a,b,c,_⟩ := co_nhds h x s m
  exact ⟨t,a,b,c⟩

lemma co_td [T2Space G] (h : COBase G) : TotallyDisconnectedSpace G := by
  apply totallyDisconnectedSpace_iff_connectedComponent_singleton.mpr
  intro x
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro y m
  by_contra n
  obtain ⟨t,a,b,c,o⟩ := co_nhds h x ({y} : Set G)ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ≠ y from Ne.symm n))
  exact b ((show IsClopen t from ⟨c.isClosed,o⟩).connectedComponent_subset
    (mem_of_mem_nhds a) m) rfl

omit [IsTopologicalGroup G] in
lemma LocN.comap {Y : Type v} [Group Y] [TopologicalSpace Y] {D : Subgroup Y}
    (l : LocN D) {f : G →* Y} (c : Continuous f) : LocN (D.comap f) := by
  filter_upwards [(c.tendsto' 1 1 (map_one f)).eventually l] with g h
  apply mem_normalizer_iff.mpr
  intro x
  rw [Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_mul,map_inv]
  exact mem_normalizer_iff.mp h _

omit [IsTopologicalGroup G] in
lemma inside_open (n : Inside U A) (o : IsOpen (U : Set G)) : LocN A :=
  (near_open o).mono fun _ m => n.2 m

lemma finite_compact_sup {T : Set (Subgroup G)} (fin : T.Finite)
    (h : ∀ F ∈ T, Inside U F ∧ IsCompact (F : Set G)) :
    IsCompact ((sSup T : Subgroup G) : Set G) := by
  induction T,fin using Set.Finite.induction_on with
  | empty => simp
  | @insert F T _ _ ih =>
    have l := h F (Set.mem_insert _ _)
    have r := fun E (m : E ∈ T) => h E (Set.mem_insert_of_mem _ m)
    have sub : sSup T ≤ U := sSup_le fun E m => (r E m).1.1
    rw [sSup_insert,coe_mul_of_right_le_normalizer_left _ _ (sub.trans l.1.2)]
    exact l.2.mul (ih r)

lemma co_core (c : CO U) (o : IsOpen (A : Set G)) :
    ∃ W ≤ A, IsOpen (W : Set G) ∧ Inside U W := by
  let V := U ⊓ A
  let T := (fun g => cj g V) '' (U : Set G)
  have f : T.Finite := (c.cut o).loc.orbit c.1
  let W := sInf T
  have l : W ≤ V := sInf_le (show V ∈ T from ⟨1,one_mem _,cj_one _⟩)
  have vo := (c.cut o).2
  have p : ∀ᶠ g in 𝓝 (1 : G), ∀ F ∈ T, g ∈ F := by
    refine (eventually_all_finite f).mpr ?_
    rintro _ ⟨a,_,rfl⟩
    exact ((pull_tend a).eventually (near_open vo)).mono fun _ h => cj_iff.mpr h
  have n (g : G) (m : g ∈ U) : cj g W ≤ W := by
    refine le_sInf ?_
    rintro _ ⟨a,ha,rfl⟩
    have e := cj_mono g (sInf_le (show cj (g⁻¹*a) V ∈ T from
      ⟨_,mul_mem (inv_mem m) ha,rfl⟩))
    rwa [← cj_mul,mul_inv_cancel_left] at e
  exact ⟨W,l.trans inf_le_right,Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (p.mono fun _ h => Subgroup.mem_sInf.mpr h),l.trans inf_le_left,
    fun _ m => norm_of_cj (n _ m) (n _ (inv_mem m))⟩
end
end PSV

