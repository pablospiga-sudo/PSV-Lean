module

public import PSV.Routes

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 490000
universe u v w z
noncomputable section
namespace Series
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

namespace Chosen
variable {S} {a : LC S.Bar} {C : Subgroup S.H} {r g : S.H}
variable (p : S.Chosen a (root d) y C) (m : S.Atom a) (e : (tree d).Adj (root d) y)
local notation "X₁" => S.piece a (root d) y C
local notation "Σ₁" => sweep (generatedBy X₁ r) (root d)
include p

lemma at_pin : X₁ ⊓ S.K y = S.pin a (root d) y :=
  le_antisymm (inf_le_inf p.up le_rfl) (le_inf le_sup_right inf_le_right)

lemma at_arm : C ⊓ S.K y = S.arm a (root d) y :=
  le_antisymm (inf_le_inf p.high le_rfl) (le_inf p.low inf_le_right)

include m e

omit e in
lemma big : Infinite C := by
  by_contra! h
  obtain ⟨k,mk,ne,u,v,w⟩ := kill_thin (S.wing_big m.1)
    ((near_open (S.Kopen (root d)).2).and ((near_open (S.Kopen y).2).and (finite_thin (Set.finite_coe_iff.mp h))))
  exact ne (w (p.low ⟨⟨mk,u⟩,v⟩))

omit m in
lemma tree_edge (t : r ∈ S.holder a) (l : r • (root d) = y) (b : r • y = (root d)) :
    TreeEdge X₁ r y := by
  refine ⟨S.H_act,e,p.up.trans inf_le_right,l,b,?_⟩
  intro u h f
  have k := p.up h
  exact mem_sup_right ⟨⟨mul_mem (mul_mem t k.1) t,mem_stabilizer_iff.mpr (by
    rw [mul_smul,l,mul_smul,f,b])⟩,mem_stabilizer_iff.mpr (by
    rw [mul_smul,b,mul_smul,mem_stabilizer_iff.mp k.2,l])⟩

lemma kernel_trivial (t : r ∈ S.holder a) (l : r • (root d) = y) (b : r • y = (root d)) :
    S.wing a ⊓ fixingSubgroup S.H Σ₁ = ⊥ := by
  let F := S.wing a ⊓ fixingSubgroup S.H Σ₁
  let N := normalizer (F : Set S.H)
  have f := p.tree_edge e t l b
  have norm : generatedBy X₁ r ≤ N := by
    have hm : generatedBy X₁ r ≤ S.holder a := Subgroup.closure_le _ |>.mpr
      (Set.insert_subset t (show (X₁ : Set S.H) ⊆ S.holder a from p.up.trans inf_le_left))
    exact fun _ h => norm_inf (S.wing_norm a (hm h)) (norm_fix h (root d))
  have fix : F ≤ S.K (root d) ⊓ S.K y := by
    intro g h
    have q := (mem_fixingSubgroup_iff _).mp h.2
    exact ⟨mem_stabilizer_iff.mpr (q _ (sweep_self _ _)),mem_stabilizer_iff.mpr
      (q _ ⟨r,generator _ _,l⟩)⟩
  have inside : F ≤ S.B (root d) 1 := by
    intro g h
    apply p.detect m e ⟨h.1,(fix h).1⟩
    rw [← f.star]
    exact fun _ u => (mem_fixingSubgroup_iff _).mp h.2 _ u.2
  have q : S.branch aᶜ (root d) ≤ N := by
    apply norm_of_comm
    intro k j u z
    have v : ⁅k,u⁆ ∈ S.B (root d) 1 := comm_of_norm ((S.Bnorm _ _).2 j.2) (inside z)
    have w : S.proj ⁅k,u⁆ = 1 := by
      rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
      exact (mem_centralizer_iff.mp (LC.side_comm a j.1.2) _ z.1.2).symm
    rw [S.proj_inj (S.delta_B (root d)) v (one_mem _) (w.trans (map_one S.proj).symm)]
    exact one_mem _
  have s : StarTransitiveAt (tree d) N (root d) := by
    intro z w h j
    obtain ⟨g,u,v,n⟩ := p.wide z w h j
    exact ⟨g,(sup_le q (p.cn.1.trans ((generators _ _).trans norm))) u,v,n⟩
  exact propagation (regular_tree d).connected S.H_act e F fix s
    (by simpa only [l] using move_star S.H_act (norm (generator _ _)) s)

lemma separate (t : r ∈ S.holder a) (l : r • (root d) = y) (b : r • y = (root d))
    (u v : C) (w : u ≠ v) : ∃ z ∈ Σ₁, u.val • z ≠ v.val • z := by
  by_contra! h
  have q : v.val⁻¹*u.val ∈ S.wing a ⊓ fixingSubgroup S.H Σ₁ :=
    ⟨(S.wing a).mul_mem ((S.wing a).inv_mem (p.high v.property).1) (p.high u.property).1,(mem_fixingSubgroup_iff _).mpr
      fun z hz => by rw [mul_smul,h z hz,inv_smul_smul]⟩
  rw [p.kernel_trivial m e t l b,Subgroup.mem_bot,inv_mul_eq_one] at q
  exact w (Subtype.ext q.symm)
end Chosen

end Series
end
end PSV
