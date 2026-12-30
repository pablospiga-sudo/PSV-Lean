module
public import GS.Ends

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

section
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {X Y : Subgroup G} {g : G}
def patch (X Y : Subgroup G) (x y : V) := sweep (X ⊔ Y) x ∪ sweep (X ⊔ Y) y

lemma norm_patch (h : g ∈ X ⊔ Y) (x y : V) :
    g ∈ normalizer (fixingSubgroup G (patch X Y x y) : Set G) := by
  have e : fixingSubgroup G (patch X Y x y) = fixingSubgroup G (sweep (X ⊔ Y) x) ⊓
      fixingSubgroup G (sweep (X ⊔ Y) y) := by
    ext u
    simp [patch,mem_fixingSubgroup_iff,or_imp,forall_and]
  rw [e]
  exact norm_inf (norm_fix h x) (norm_fix h y)
end
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}
variable {a : LC S.Bar} {C X Y T Z : Subgroup S.H} {g : S.H}

def Other (a : LC S.Bar) (x y : Node d) (Y : Subgroup S.H) : Prop :=
  (∃ B, S.Chosen a y x B ∧ Y = S.piece a y x B) ∨
    (¬ S.ActiveMark a y ∧ Y = S.baseFix a y)

lemma other_exists (m : S.Atom a) (e : (tree d).Adj x y) : ∃ Y, S.Other a x y Y := by
  by_cases t : S.ActiveMark a y
  · obtain ⟨B,h⟩ := S.choose_part m t e.symm
    exact ⟨_,Or.inl ⟨B,h,rfl⟩⟩
  exact ⟨_,Or.inr ⟨t,rfl⟩⟩

lemma Other.up {S : Series.{v} d h c} {a : LC S.Bar} {Y : Subgroup S.H}
    (b : S.Other a x y Y) : Y ≤ S.baseFix a y := by
  rcases b with ⟨_,p,rfl⟩ | ⟨_,rfl⟩
  · exact p.up
  exact le_rfl

lemma fixed_closed (M : Set (Node d)) : IsClosed (fixingSubgroup S.H M : Set S.H) := by
  have e : (fixingSubgroup S.H M : Set S.H) = ⋂ z ∈ M, (S.K z : Set S.H) := by
    ext g
    simp only [Set.mem_iInter,SetLike.mem_coe,mem_fixingSubgroup_iff,K,mem_stabilizer_iff]
  rw [e]
  exact isClosed_biInter fun z _ => (S.Kopen z).1.isClosed

namespace Chosen
variable {S}
variable (p : S.Chosen a x y C) (m : S.Atom a) (e : (tree d).Adj x y)
local notation "X₁" => S.piece a x y C
local notation "Σ₁" => patch X₁ Y x y
include p m e

lemma wide_normal (act : S.ActiveMark a x) (q : S.Other a x y Y)
    (N : Subgroup S.H) (l : X₁ ⊔ Y ≤ N) (r : S.wing aᶜ ≤ N) : N.FiniteIndex := by
  have o := Subgroup.isOpen_mono
    (show S.pin a x y ≤ N from le_sup_right.trans (le_sup_left.trans l)) (S.pin_open a x y)
  have f := S.star_mono (sup_le (inf_le_left.trans r) (p.cn.1.trans (le_sup_left.trans l))) p.wide
  rcases q with ⟨_,b,rfl⟩ | ⟨_,rfl⟩
  · exact S.finite_two e N o f (S.star_mono
      (sup_le (inf_le_left.trans r) (b.cn.1.trans (le_sup_right.trans l))) b.wide)
  apply S.finite_side y N o
  intro z hz
  have ty := (flip hz).trans (flip e.symm).symm
  by_cases u : ∃ b ∈ S.holder a, b • x = z
  · obtain ⟨b,hb,hx⟩ := u
    have d := (S.H_act b⁻¹ _ _).mp hz
    rw [← hx,inv_smul_smul] at d
    obtain ⟨u,hu,ux,uy⟩ := S.both_star m act _ _ e d.symm
    have j : u ∈ S.holder a := by
      apply (show S.branch aᶜ x ⊔ S.branch a x ≤ S.holder a from ?_) hu
      exact sup_le (inf_le_left.trans ((S.wing_holds _).trans_eq S.holds_c))
        (inf_le_left.trans (S.wing_holds _))
    have h := move_star S.H_act (show b*u ∈ N from l (mem_sup_right
      (show b*u ∈ S.baseFix a y from ⟨mul_mem hb j,mem_stabilizer_iff.mpr
        (by rw [mul_smul,uy,smul_inv_smul])⟩))) f
    rwa [mul_smul,ux,hx] at h
  exact S.star_mono (inf_le_left.trans r) (S.outside m act ty u)

lemma kernel_trivial (act : S.ActiveMark a x) (q : S.Other a x y Y) :
    S.wing a ⊓ fixingSubgroup S.H Σ₁ = ⊥ := by
  let F := S.wing a ⊓ fixingSubgroup S.H Σ₁
  let D := F.map S.proj
  let N := (normalizer (D : Set S.Bar)).comap S.proj
  have fm : F ≤ S.K x ⊓ S.K y := by
    intro g h
    have u := (mem_fixingSubgroup_iff _).mp h.2
    exact ⟨mem_stabilizer_iff.mpr (u _ (Or.inl (sweep_self _ _))),
      mem_stabilizer_iff.mpr (u _ (Or.inr (sweep_self _ _)))⟩
  have eq : F = S.branch a x ⊓ fixingSubgroup S.H Σ₁ :=
    le_antisymm (fun _ h => ⟨⟨h.1,(fm h).1⟩,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩)
  have k : IsCompact (F : Set S.H) := by
    rw [eq]
    exact (S.branch_compact a x).inter_right (S.fixed_closed _)
  have hold : X₁ ⊔ Y ≤ S.holder a :=
    sup_le (p.up.trans inf_le_left) (q.up.trans inf_le_left)
  have l : X₁ ⊔ Y ≤ N := by
    intro g h
    apply norm_iff.mpr
    unfold D
    rw [← S.project_cj]
    have r : g ∈ normalizer (F : Set S.H) := norm_inf (S.wing_norm a (hold h)) (norm_patch h x y)
    rw [cj_id r]
  have r : S.wing aᶜ ≤ N := by
    intro u v
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    rintro _ ⟨b,h,rfl⟩
    exact mem_centralizer_iff.mp (LC.side_comm a v.2) _ h.1.2
  have o := Subgroup.isOpen_mono
    (show S.pin a x y ≤ N from le_sup_right.trans (le_sup_left.trans l)) (S.pin_open a x y)
  have z := S.obstruction D (k.image S.project_cont) o (p.wide_normal m e act q N l r)
  apply eq_bot_iff.mpr
  intro g h
  have hg : S.proj g ∈ D := ⟨g,h,rfl⟩
  rw [z,Subgroup.mem_bot] at hg
  have j : g ∈ arcGroup S.smallH x y ⊓ delta S.H := ⟨⟨h.1.1,fm h⟩,(S.project_ker g).mp hg⟩
  rwa [S.delta_arc e] at j

lemma separate (act : S.ActiveMark a x) (q : S.Other a x y Y)
    (u v : C) (w : u ≠ v) : ∃ z ∈ Σ₁, u.val • z ≠ v.val • z := by
  by_contra! h
  have r : v.val⁻¹*u.val ∈ S.wing a ⊓ fixingSubgroup S.H Σ₁ :=
    ⟨(S.wing a).mul_mem ((S.wing a).inv_mem (p.high v.property).1) (p.high u.property).1,
      (mem_fixingSubgroup_iff _).mpr fun z hz => by rw [mul_smul,h z hz,inv_smul_smul]⟩
  rw [p.kernel_trivial m e act q,Subgroup.mem_bot,inv_mul_eq_one] at r
  exact w (Subtype.ext r.symm)
end Chosen

end Series
end
end GS
