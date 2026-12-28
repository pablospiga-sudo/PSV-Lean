module

public import PSV.Wing

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {G : Type u} [Group G] {A B : Subgroup G} {g : G}
lemma factor_left (n : B ≤ normalizer (A : Set G)) (m : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a*b = g := by
  change g ∈ ((A ⊔ B : Subgroup G) : Set G) at m
  rw [coe_mul_of_right_le_normalizer_left _ _ n] at m
  exact m
lemma factor_right (n : A ≤ normalizer (B : Set G)) (m : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a*b = g := by
  change g ∈ ((A ⊔ B : Subgroup G) : Set G) at m
  rw [coe_mul_of_left_le_normalizer_right _ _ n] at m
  exact m

namespace Series
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {a : LC S.Bar} {g : S.H}
abbrev baseFix (a : LC S.Bar) (x : Node d) := S.holder a ⊓ S.K x

lemma adj_move (m : g ∈ S.K x) (e : (tree d).Adj x y) : (tree d).Adj x (g • y) := by
  have t := (S.H_act g _ _).mp e
  rwa [mem_stabilizer_iff.mp m] at t

lemma branch_norm (a : LC S.Bar) (x : Node d) :
    S.baseFix a x ≤ normalizer (S.branch a x : Set S.H) :=
  fun _ m => norm_inf (S.wing_norm a m.1) (le_normalizer m.2)

lemma other_norm (a : LC S.Bar) (x : Node d) :
    S.baseFix a x ≤ normalizer (S.branch aᶜ x : Set S.H) :=
  fun _ m => S.branch_norm _ _ ⟨by rw [S.holds_c];exact m.1,m.2⟩

lemma branch_base (a : LC S.Bar) (x : Node d) : S.branch a x ≤ S.baseFix a x :=
  inf_le_inf (S.wing_holds a) le_rfl

lemma omit_star (e : (tree d).Adj x y) (n : a ≠ ⊥) :
    ¬ StarTransitiveAt (tree d) (S.branch aᶜ x) x := by
  intro tr
  let D := (S.branch a y).map S.proj
  let V := normalizer (D : Set S.Bar)
  let N := V.comap S.proj
  have l : S.baseFix a y ≤ N := by
    intro g m
    apply norm_iff.mpr
    unfold D
    rw [← S.project_cj,cj_id (S.branch_norm _ _ m)]
  have o : IsOpen (N : Set S.H) :=
    Subgroup.isOpen_mono l ((S.holds_open _).inter (S.Kopen _).2)
  have p : StarTransitiveAt (tree d) N x := by
    intro b c f k
    obtain ⟨u,m,t,v⟩ := tr b c f k
    refine ⟨u,?_,t,v⟩
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,h,rfl⟩
    exact mem_centralizer_iff.mp (LC.side_comm a m.1.2) _ h.1.2
  have q : StarTransitiveAt (tree d) N y := by
    intro b c f k
    obtain ⟨u,m,t,v⟩ := S.holder_star a y b c f k
    exact ⟨u,l ⟨m,mem_stabilizer_iff.mpr t⟩,t,v⟩
  let _ := S.finite_two e N o p q
  have eq : N.map S.proj = V := by
    apply le_antisymm (Subgroup.map_comap_le _ _)
    intro k h
    obtain ⟨b,rfl⟩ := S.project_surj k
    exact ⟨b,h,rfl⟩
  have f : V.FiniteIndex := eq ▸ FiniteIndex.map_of_surjective (H := N) S.project_surj
  have r : IsOpen (V : Set S.Bar) := eq ▸ (show IsOpen (N.map S.proj : Set S.Bar) from S.project_open _ o)
  have b := S.finite_index_obstruction r (show Inside V D from ⟨le_normalizer,le_rfl⟩)
    ((S.branch_compact a y).image S.project_cont)
  obtain ⟨k,m,u,h⟩ := kill_thin (S.wing_big n) (near_open (S.Bopen y 1).2)
  have z : S.proj k ∈ D := ⟨k,⟨m,ball_stab h⟩,rfl⟩
  rw [b,Subgroup.mem_bot] at z
  exact u (S.proj_inj (S.delta_B y) h (one_mem _) (z.trans (map_one S.proj).symm))

lemma arc_in_holder (m : S.Atom a) (e : (tree d).Adj x y) (f : (tree d).Adj u w) :
    ∃ g ∈ S.holder a, g • x = u ∧ g • y = w := by
  obtain ⟨v,k,mk,hk⟩ := S.wing_active m.1
  have r (b z : Node d) (l : (tree d).Adj b z) : ∃ t ∈ S.holder a, t • v = b := by
    by_contra! h
    apply S.omit_star l m.1
    apply S.star_force hk
    intro g hg
    refine ⟨S.wing_omit m (fun w => h _ w hg) (cj_in g mk),mem_stabilizer_iff.mpr ?_⟩
    rw [← hg,mul_smul,inv_smul_smul,mul_smul,hk.2.1]
  obtain ⟨t,mt,ht⟩ := r x y e
  obtain ⟨s,ms,hs⟩ := r u w f
  have j : (s*t⁻¹) • x = u := by rw [← ht,mul_smul,inv_smul_smul,hs]
  have z := (S.H_act (s*t⁻¹) _ _).mp e
  rw [j] at z
  obtain ⟨b,mb,bx,by'⟩ := S.holder_star a u _ _ z f
  exact ⟨b*(s*t⁻¹),mul_mem mb (mul_mem ms (inv_mem mt)),by rw [mul_smul,j,bx],
    by rw [mul_smul,by']⟩

lemma active_here (m : S.Atom a) (e : (tree d).Adj x y) :
    ∃ k ∈ S.branch a x, S.ActiveAt k x := by
  obtain ⟨v,k,mk,hk⟩ := S.wing_active m.1
  obtain ⟨u,f,_⟩ := hk.2.2.1
  obtain ⟨g,mg,r,_⟩ := S.arc_in_holder m f e
  have h := S.active_move hk g
  rw [r] at h
  exact ⟨_,⟨(mem_normalizer_iff.mp (S.wing_norm a mg) _).mp mk,mem_stabilizer_iff.mpr h.2.1⟩,h⟩

lemma both_star (m : S.Atom a) (e : (tree d).Adj x y) :
    StarTransitiveAt (tree d) (S.branch aᶜ x ⊔ S.branch a x) x := by
  obtain ⟨k,mk,hk⟩ := S.active_here m e
  apply S.star_force hk
  intro g h
  by_cases r : g ∈ S.holder a
  · exact mem_sup_right ((mem_normalizer_iff.mp (S.branch_norm _ _ ⟨r,mem_stabilizer_iff.mpr h⟩) _).mp mk)
  exact mem_sup_left ⟨S.wing_omit m r (cj_in g mk.1),mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_eq_iff.mpr h.symm,mul_smul,hk.2.1,h])⟩
end Series

end
end PSV
