module

public import PSV.Door

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

def agreesOn {V : Type u} {G : Type v} {L : Type w} [SMul G V] [SMul L V]
    (Y : Set V) (g : G) (l : L) := ∀ z ∈ Y, g • z = l • z
def traceMap {G : Type v} [Group G] {D : Type w} [Group D] {X : Subgroup G}
    (f : X →* D) (g : G) (u : D) := ∃ h : g ∈ X, f ⟨g,h⟩ = u

def stars {d : ℕ} (x y : Node d) := Series.disk x 1 ∪ Series.disk y 1

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

namespace Chosen
variable {S} {a : LC S.Bar} {C : Subgroup S.H} {r g : S.H}
variable (p : S.Chosen a (root d) y C) (m : S.Atom a) (e : (tree d).Adj (root d) y)
variable (t : r ∈ S.holder a) (l : r • root d = y) (b : r • y = root d)
local notation "o" => root d
local notation "X₁" => S.piece a (root d) y C
local notation "T₁" => S.pin a (root d) y
local notation "E₁" => S.door a (root d) y
local notation "W₁" => S.localKer a (root d) y C
local notation "B₁" => W₁ ⊓ cj r W₁

include p m e
lemma sees (h : ∀ z ∈ disk o 1, g • z = z) : g ∈ W₁ := by
  have f (z) (l : (tree d).Adj o z) := h z (dist_eq_one_iff_adj.mpr l).le
  have u := h o (by simp [disk])
  exact mem_sup_right ⟨mem_sup_right ⟨⟨p.visible m e u f,mem_stabilizer_iff.mpr u⟩,
    mem_stabilizer_iff.mpr (f _ e)⟩,(mem_fixingSubgroup_iff _).mpr fun z l => f _ (p.within e l)⟩

lemma local_index : 0 < (W₁).relIndex X₁ := by
  have w : IsOpen (W₁ : Set S.H) := Subgroup.isOpen_mono
    (show S.B o 1 ≤ W₁ from fun _ h => p.sees m e (in_ball.mp h).2) (S.Bopen _ _).2
  have u : IsOpen (X₁ : Set S.H) := Subgroup.isOpen_mono p.local_normal.1 w
  have k := (S.Kopen o).1.of_isClosed_subset ((X₁).isClosed_of_isOpen u) (p.up.trans inf_le_right)
  let _ := isCompact_iff_compactSpace.mp k
  let _ : ((W₁).subgroupOf X₁).FiniteIndex := finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ (w.preimage continuous_subtypeVal))
  exact index_pos (H := (W₁).subgroupOf X₁)

include t l b
lemma cost : 0 < (B₁).relIndex E₁ ∧ (B₁).relIndex E₁ ≤ 2*((W₁).relIndex X₁)^2 := by
  have u : T₁ ≤ X₁ := le_sup_right
  exact edge_index (two_index e t l b) pin_sub u
    ((pin_conj t l b).ge.trans (cj_mono r u)) (p.cut_in l) (p.local_index m e) rfl
    (relIndex_map_map_of_injective _ _ (MulAut.conj r).injective)

omit t b in
lemma cut_sees (h : ∀ z ∈ stars o y, g • z = z) : g ∈ B₁ := by
  refine ⟨p.sees m e (fun z hz => h _ (Or.inl hz)),cj_iff.mpr (p.sees m e ?_)⟩
  intro z hz
  rw [mul_smul,mul_smul,inv_smul_eq_iff]
  apply h
  right
  change (tree d).dist y (r • z) ≤ 1
  rw [← l]
  exact (S.tree_distance o r z).le.trans hz

omit m e t l b in
lemma decomposition : Factors (C.subgroupOf X₁) ((T₁).subgroupOf X₁) := by
  intro g
  obtain ⟨k,h,z,w,t⟩ := p.split g.property
  exact ⟨⟨k,mem_sup_left h⟩,h,⟨⟨z,mem_sup_right w⟩,w⟩,Subtype.ext t⟩

theorem maps : ∃ (D : Type) (_ : Group D) (_ : Finite D)
    (v : X₁ →* D) (q : E₁ →* D),
    Nat.card D ≤ 2*((W₁).relIndex X₁)^2 ∧
    (∀ g ∈ T₁, ∀ u, traceMap v g u ↔ traceMap q g u) ∧
    (∀ g ∈ C, traceMap v g 1) ∧
    (∀ g, traceMap v g 1 → ∃ k ∈ C, agreesOn (sweep X₁ y) g k) ∧
    (∀ g : S.H, (∀ z ∈ stars o y, g • z = z) → traceMap q g 1) := by
  let N := (B₁).subgroupOf E₁
  have k := p.cut_normal t l b
  let _ : N.Normal := (normal_subgroupOf_iff_le_normalizer k.1).mpr k.2
  let D := E₁ ⧸ N
  let q : E₁ →* D := QuotientGroup.mk' N
  have cost := p.cost m e t l b
  let _ : Finite D := Nat.finite_of_card_ne_zero cost.1.ne'
  let j : (T₁).subgroupOf X₁ →* E₁ :=
    { toFun := fun z => ⟨z.val.val,pin_sub z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let _ := (normal_subgroupOf_iff_le_normalizer p.cn.1).mpr p.cn.2
  have kill (z : (T₁).subgroupOf X₁) (h : z.val ∈ C.subgroupOf X₁) : (q.comp j) z = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (p.cut_arm t l b ⟨h,(show z.val.val ∈ T₁ from z.property).2⟩)
  obtain ⟨v,⟨agr,van⟩,_⟩ := compatible_map p.decomposition (q.comp j) kill
  refine ⟨D,inferInstance,inferInstance,v,q,cost.2,?_,fun g h => ⟨mem_sup_left h,
    van (show (⟨g,mem_sup_left h⟩ : X₁) ∈ C.subgroupOf X₁ from h)⟩,?_,?_⟩
  · intro g h u
    have d := agr ⟨⟨g,mem_sup_right h⟩,h⟩
    exact ⟨fun ⟨_,w⟩ => ⟨pin_sub h,d.symm.trans w⟩,fun ⟨_,w⟩ => ⟨mem_sup_right h,d.trans w⟩⟩
  · rintro g ⟨h,w⟩
    obtain ⟨c,hc,z,hz,l⟩ := (kernel_product p.decomposition (q.comp j) v agr van ⟨g,h⟩).mp w
    have u : z.val.val ∈ B₁ := (QuotientGroup.eq_one_iff (j z)).mp hz
    apply p.local_act
    rw [← show c.val * z.val.val = g from congrArg Subtype.val l]
    exact (W₁).mul_mem (mem_sup_left hc) u.1
  intro g h
  have s := p.cut_sees m e l h
  exact ⟨k.1 s,(QuotientGroup.eq_one_iff _).mpr s⟩
end Chosen
end Series

end
end PSV
