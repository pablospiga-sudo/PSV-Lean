module

public import GS.Wing

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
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
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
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

def Essential (a : LC S.Bar) (x : Node d) :=
  ¬ StarTransitiveAt (tree d) (S.branch aᶜ x) x

lemma obstruction (D : Subgroup S.Bar) (compact : IsCompact (D : Set S.Bar))
    (op : IsOpen ((normalizer (D : Set S.Bar)).comap S.proj : Set S.H))
    (fin : ((normalizer (D : Set S.Bar)).comap S.proj).FiniteIndex) : D = ⊥ := by
  let V := normalizer (D : Set S.Bar)
  let N := V.comap S.proj
  have o : IsOpen (N : Set S.H) := op
  have eq : N.map S.proj = V := by
    apply le_antisymm (Subgroup.map_comap_le _ _)
    intro k h
    obtain ⟨b,rfl⟩ := S.project_surj k
    exact ⟨b,h,rfl⟩
  have f : V.FiniteIndex := eq ▸ FiniteIndex.map_of_surjective (H := N) S.project_surj
  have r : IsOpen (V : Set S.Bar) := eq ▸ (show IsOpen (N.map S.proj : Set S.Bar) from S.project_open _ o)
  exact S.finite_index_obstruction r (show Inside V D from ⟨le_normalizer,le_rfl⟩)
    compact

lemma must_omit (n : a ≠ ⊥) (y : Node d)
    (test : ∀ N : Subgroup S.H, S.baseFix a y ≤ N → IsOpen (N : Set S.H) →
      S.wing aᶜ ≤ N → N.FiniteIndex) : False := by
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
  have p : S.wing aᶜ ≤ N := by
    intro u m
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,h,rfl⟩
    exact mem_centralizer_iff.mp (LC.side_comm a m.2) _ h.1.2
  have b := S.obstruction D ((S.branch_compact a y).image S.project_cont) o (test N l o p)
  obtain ⟨k,m,u,h⟩ := kill_thin (S.wing_big n) (near_open (S.Bopen y 1).2)
  have z : S.proj k ∈ D := ⟨k,⟨m,ball_stab h⟩,rfl⟩
  rw [b,Subgroup.mem_bot] at z
  exact u (S.proj_inj (S.delta_B y) h (one_mem _) (z.trans (map_one S.proj).symm))

lemma omit_star (e : (tree d).Adj x y) (n : a ≠ ⊥)
    (tr : StarTransitiveAt (tree d) (S.holder a) y) : S.Essential a x := by
  intro r
  apply S.must_omit n y
  intro N l o p
  apply S.finite_two e N o
  · intro b c f k
    obtain ⟨u,m,t,v⟩ := r b c f k
    exact ⟨u,p m.1,t,v⟩
  intro b c f k
  obtain ⟨u,m,t,v⟩ := tr b c f k
  exact ⟨u,l ⟨m,mem_stabilizer_iff.mpr t⟩,t,v⟩

lemma cover_marks (n : a ≠ ⊥) (y : Node d) :
    ∃ z, (tree d).Adj y z ∧ S.Essential a z := by
  by_contra! h
  apply S.must_omit n y
  intro N _ o p
  apply S.finite_side y N o
  intro z hz b c f k
  obtain ⟨u,m,t,v⟩ := not_not.mp (h z hz) b c f k
  exact ⟨u,p m.1,t,v⟩

def ActiveMark (a : LC S.Bar) (x : Node d) := ∃ k ∈ S.branch a x, S.ActiveAt k x

lemma outside (m : S.Atom a) (act : S.ActiveMark a x) (t : colour z = colour x)
    (no : ¬ ∃ g ∈ S.holder a, g • x = z) : StarTransitiveAt (tree d) (S.branch aᶜ z) z := by
  obtain ⟨k,mk,hk⟩ := act
  apply S.star_force hk _ t
  intro g hg
  refine ⟨S.wing_omit m (fun w => no ⟨g,w,hg⟩) (cj_in g mk.1),mem_stabilizer_iff.mpr ?_⟩
  rw [← hg,mul_smul,inv_smul_smul,mul_smul,hk.2.1]

lemma essential (m : S.Atom a) (act : S.ActiveMark a x) (e : (tree d).Adj x y) :
    S.Essential a x := by
  obtain ⟨z,f,q⟩ := S.cover_marks m.1 y
  obtain ⟨g,mg,rfl⟩ := Classical.byContradiction fun h => q (S.outside m act
    ((flip f).trans (flip e.symm).symm) h)
  intro h
  apply q
  have f₁ := S.wing_norm aᶜ (show g ∈ S.holder aᶜ from by rw [S.holds_c]; exact mg)
  intro u w l r
  obtain ⟨b,hb,d₁,d₂⟩ := h (g⁻¹ • u) (g⁻¹ • w)
    ((S.H_act g _ _).mpr (by rwa [smul_inv_smul]))
    ((S.H_act g _ _).mpr (by rwa [smul_inv_smul]))
  have d₃ : (g*b*g⁻¹) • (g • x) = g • x := by rw [mul_smul,inv_smul_smul,mul_smul,d₁]
  exact ⟨_,⟨(mem_normalizer_iff.mp f₁ _).mp hb.1,mem_stabilizer_iff.mpr d₃⟩,d₃,
    by rw [mul_smul,mul_smul,d₂,smul_inv_smul]⟩

lemma both_star (m : S.Atom a) (act : S.ActiveMark a x) :
    StarTransitiveAt (tree d) (S.branch aᶜ x ⊔ S.branch a x) x := by
  obtain ⟨k,mk,hk⟩ := act
  apply S.star_force hk _ rfl
  intro g h
  by_cases r : g ∈ S.holder a
  · exact mem_sup_right ((mem_normalizer_iff.mp (S.branch_norm _ _ ⟨r,mem_stabilizer_iff.mpr h⟩) _).mp mk)
  exact mem_sup_left ⟨S.wing_omit m r (cj_in g mk.1),mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_eq_iff.mpr h.symm,mul_smul,hk.2.1,h])⟩
end Series

end
end GS
