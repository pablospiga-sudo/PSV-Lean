module

public import GS.Pick

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {V : Type u} {G : Type v} [Group G] [MulAction G V]
variable {A B C X : Subgroup G} {x y z : V} {g : G}

lemma norm_fix (m : g ∈ X) (y : V) :
    g ∈ normalizer (fixingSubgroup G (sweep X y) : Set G) := by
  apply norm_of_cj
  · rintro _ ⟨k,h,rfl⟩
    apply (mem_fixingSubgroup_iff G).mpr
    intro z l
    change (g*k*g⁻¹) • z = z
    rw [mul_smul,mul_smul,(mem_fixingSubgroup_iff G).mp h _ (sweep_back m l),smul_inv_smul]
  rintro _ ⟨k,h,rfl⟩
  apply (mem_fixingSubgroup_iff G).mpr
  intro z l
  change (g⁻¹*k*(g⁻¹)⁻¹) • z = z
  rw [inv_inv,mul_smul,mul_smul,(mem_fixingSubgroup_iff G).mp h _ (sweep_go m l),inv_smul_smul]

namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

namespace Chosen
variable {S} {a : LC S.Bar} {C B : Subgroup S.H} {g : S.H}
variable (p : S.Chosen a x y C)
local notation "X₁" => S.piece a x y C
local notation "Q₁" => S.branch aᶜ x
include p

lemma cn : Inside X₁ C := ⟨le_sup_left,sup_le le_normalizer p.norm⟩
lemma within (e : (tree d).Adj x y) : sweep X₁ y ⊆ (tree d).neighborSet x :=
  S.in_star e (p.up.trans inf_le_right)

lemma must (m : S.Atom a) (e : (tree d).Adj x y) (l : B ≤ C)
    (n : X₁ ≤ normalizer (B : Set S.H)) (k : g ∈ B) (v : S.ActiveAt g x) :
    sweep X₁ y ⊆ sweep B y := by
  have tr : StarTransitiveAt (tree d) (Q₁ ⊔ B) x := by
    apply S.star_force v _ rfl
    intro u h
    by_cases r : u ∈ S.holder a
    · obtain ⟨q,mq,b,mb,f⟩ := p.cover e (S.adj_move (mem_stabilizer_iff.mpr h) e)
      have tq : q ∈ S.baseFix a x := by
        have j := S.branch_base _ _ mq
        rw [baseFix,S.holds_c] at j;exact j
      have j : (q*b)⁻¹*u ∈ S.pin a x y :=
        ⟨(S.baseFix a x).mul_mem (inv_mem (mul_mem tq (p.up (mem_sup_left mb))))
          ⟨r,mem_stabilizer_iff.mpr h⟩,mem_stabilizer_iff.mpr (by rw [mul_smul,inv_smul_eq_iff,mul_smul,f])⟩
      have w : q⁻¹*u ∈ X₁ := by
        simpa [mul_assoc] using (show b*((q*b)⁻¹*u) ∈ X₁ from mul_mem (mem_sup_left mb) (mem_sup_right j))
      have d := (mem_normalizer_iff.mp (n w) g).mp k
      simpa [mul_assoc] using (show q*((q⁻¹*u)*g*(q⁻¹*u)⁻¹)*q⁻¹ ∈ Q₁ ⊔ B from
        mul_mem (mul_mem (mem_sup_left mq) (mem_sup_right d)) (mem_sup_left (inv_mem mq)))
    exact mem_sup_left ⟨S.wing_omit m r (cj_in u (p.high (l k)).1),mem_stabilizer_iff.mpr (by
      rw [mul_smul,inv_smul_eq_iff.mpr h.symm,mul_smul,v.2.1,h])⟩
  let T := S.arm a x y
  have tx : T ≤ S.pin a x y := inf_le_inf (S.branch_base _ _) le_rfl
  have d : S.Pick a x y (B ⊔ T) := by
    refine ⟨le_sup_right,(sup_le l p.low).trans p.high,?_,?_⟩
    · exact fun _ u => norm_sup (n (mem_sup_right u)) (norm_inf (S.branch_norm _ _ u.1) (le_normalizer u.2))
    intro z w f j
    obtain ⟨k,mk,b,r⟩ := tr z w f j
    exact ⟨k,(sup_le_sup_left (show B ≤ B ⊔ T from le_sup_left) Q₁) mk,b,r⟩
  intro z hz
  obtain ⟨b,mb,rfl⟩ := p.full hz
  obtain ⟨v,hv,t,ht,rfl⟩ := factor_left (tx.trans (le_sup_right.trans n)) (p.least _ (sup_le l p.low) d mb)
  exact ⟨v,hv,by rw [mul_smul,mem_stabilizer_iff.mp ht.2]⟩

lemma relative (m : S.Atom a) (e : (tree d).Adj x y) : StarPair X₁ C y := by
  refine ⟨p.cn,p.full,?_⟩
  rintro B l n g k ⟨⟨u,h,f⟩,z,r,v⟩
  have b := p.high (l k)
  exact p.must m e l n k ⟨b.1.1,mem_stabilizer_iff.mp b.2,⟨u,p.within e h,f⟩,z,p.within e r,v⟩

lemma detect (es : S.Essential a x) (m : S.Atom a) (e : (tree d).Adj x y) (k : g ∈ S.branch a x)
    (f : ∀ z ∈ sweep X₁ y, g • z = z) : g ∈ S.B x 1 := by
  have fy := f _ (sweep_self _ _)
  apply in_ball.mpr
  refine ⟨k.1.1,fun z hz => ?_⟩
  have gx := mem_stabilizer_iff.mp k.2
  by_cases u : x = z
  · rwa [← u]
  have j := (biregular_tree d).connected.dist_eq_zero_iff.not.mpr u
  by_contra v
  let B := C ⊓ fixingSubgroup S.H (sweep X₁ y)
  have l : X₁ ≤ normalizer (B : Set S.H) := fun _ h => norm_inf (p.cn.2 h) (norm_fix h y)
  have r := p.must m e inf_le_left l (g := g)
    ⟨p.low ⟨k,mem_stabilizer_iff.mpr fy⟩,(mem_fixingSubgroup_iff _).mpr f⟩
    ⟨k.1.1,gx,⟨y,e,fy⟩,z,dist_eq_one_iff_adj.mp (by omega),v⟩
  obtain ⟨b,hb,t,ht,n⟩ := (Set.one_lt_ncard ((S.star_finite x).subset (p.within e))).mp (p.lower es e)
  have only (w) (i : w ∈ sweep X₁ y) : y = w := by
    obtain ⟨a,ma,rfl⟩ := r i
    exact ((mem_fixingSubgroup_iff _).mp ma.2 y (sweep_self _ _)).symm
  exact n ((only _ hb).symm.trans (only _ ht))

lemma visible (es : S.Essential a x) (m : S.Atom a) (e : (tree d).Adj x y) (h : g • x = x)
    (f : ∀ z, (tree d).Adj x z → g • z = z) : g ∈ S.holder a := by
  by_contra l
  apply es
  apply sweep_trans _ inf_le_right (y := y)
  intro z hz
  obtain ⟨q,mq,k,mk,rfl⟩ := p.cover e hz
  have u := p.high mk
  have n : g*k*g⁻¹ ∈ Q₁ := ⟨S.wing_omit m l (cj_in g u.1),mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_eq_iff.mpr h.symm,mul_smul,mem_stabilizer_iff.mp u.2,h])⟩
  exact ⟨q*(g*k*g⁻¹),mul_mem mq n,by
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr (f _ e).symm,mul_smul,f _ (S.adj_move u.2 e)]⟩
end Chosen
end Series

end
end GS
