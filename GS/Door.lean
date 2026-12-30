module
public import GS.RestrictedAction

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}
variable {a : LC S.Bar} {C X Y T Z : Subgroup S.H} {g : S.H}

lemma disk_nest (e : (tree d).Adj x y) (i : ℕ) : disk x i ⊆ disk y (i+1) := by
  intro z h
  have t : (tree d).dist y z ≤ (tree d).dist y x + (tree d).dist x z :=
    (biregular_tree d).connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr e.symm] at t
  change (tree d).dist x z ≤ i at h
  change (tree d).dist y z ≤ i+1
  omega

abbrev deepFix (y : Node d) := fixingSubgroup S.H (disk y 2)

lemma deep_normal (y : Node d) : S.K y ≤ normalizer (S.deepFix y : Set S.H) := by
  have mk (k : S.H) (h : k ∈ S.K y) : cj k (S.deepFix y) ≤ S.deepFix y := by
    rintro _ ⟨b,v,rfl⟩
    apply (mem_fixingSubgroup_iff _).mpr
    intro w t
    change (k*b*k⁻¹) • w = w
    rw [mul_smul,mul_smul,(mem_fixingSubgroup_iff _).mp v _
      (S.move_disk (mem_stabilizer_iff.mp (inv_mem h)) t),smul_inv_smul]
  exact fun k m => norm_of_cj (mk k m) (mk _ (inv_mem m))

lemma deep_open (y : Node d) : IsOpen (S.deepFix y : Set S.H) :=
  Subgroup.isOpen_mono (show S.B y 2 ≤ S.deepFix y from fun _ h =>
    (mem_fixingSubgroup_iff _).mpr (in_ball.mp h).2) (S.Bopen _ _).2

lemma deep_pin (m : S.Atom a) (e : (tree d).Adj x y) (act : S.ActiveMark a x) :
    S.deepFix y ≤ S.pin a x y := by
  obtain ⟨C,p⟩ := S.choose_part m act e
  intro g h
  have f := (mem_fixingSubgroup_iff _).mp h
  have r := f x (disk_nest e 1 (by simp [disk]))
  exact ⟨⟨p.visible (S.essential m act e) m e r (fun _ k =>
    f _ (disk_nest e 1 (dist_eq_one_iff_adj.mpr k).le)),mem_stabilizer_iff.mpr r⟩,
    mem_stabilizer_iff.mpr (f y (by simp [disk]))⟩

/-- Either quotient the common pin, or quotient the whole second endpoint.
The same small normal subgroup works in both cases. -/
lemma quotient_at (m : S.Atom a) (e : (tree d).Adj x y) (act : S.ActiveMark a x)
    (lo : S.pin a x y ≤ Z) (hi : Z ≤ S.K y)
    (r : Z ≤ normalizer (S.arm a x y : Set S.H)) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (q : Z →* D),
      ∀ g, traceMap q g 1 ↔ g ∈ S.arm a x y ⊔ S.deepFix y := by
  let B := S.arm a x y ⊔ S.deepFix y
  have l : B ≤ Z := (sup_le (S.arm_pin _ _ _) (S.deep_pin m e act)).trans lo
  let N := B.subgroupOf Z
  let _ : N.Normal := (normal_subgroupOf_iff_le_normalizer l).mpr fun _ h =>
    norm_sup (r h) (S.deep_normal _ (hi h))
  have o := Subgroup.isOpen_mono (show S.deepFix y ≤ B from le_sup_right) (S.deep_open y)
  have k := (S.Kopen y).1.of_isClosed_subset (Z.isClosed_of_isOpen (Subgroup.isOpen_mono l o)) hi
  let _ := isCompact_iff_compactSpace.mp k
  let _ : Finite (Z ⧸ N) := Subgroup.quotient_finite_of_isOpen N (o.preimage continuous_subtypeVal)
  refine ⟨Z ⧸ N,inferInstance,inferInstance,QuotientGroup.mk' N,fun g => ?_⟩
  have test (u : Z) : QuotientGroup.mk' N u = 1 ↔ u ∈ N := QuotientGroup.eq_one_iff u
  exact ⟨fun ⟨h,u⟩ => (test ⟨g,h⟩).mp u, fun t => ⟨l t,(test ⟨g,l t⟩).mpr t⟩⟩

variable {D : Type} [Group D]

structure Selected (x y : Node d) (X C : Subgroup S.H) (v : X →* D) : Prop where
  fix : X ≤ S.K x
  sub : C ≤ X
  pair : StarPair X C y ∨ C = ⊥
  kill : ∀ g ∈ C, traceMap v g 1
  small : ∀ g, traceMap v g 1 → ∃ k ∈ C, agreesOn (sweep X y) g k

namespace Chosen
variable {S}
variable (p : S.Chosen a x y C)
local notation "X₁" => S.piece a x y C
local notation "T₁" => S.pin a x y
include p

lemma decomposition : Factors (C.subgroupOf X₁) ((T₁).subgroupOf X₁) := by
  intro g
  obtain ⟨k,h,z,w,t⟩ := p.split g.property
  exact ⟨⟨k,mem_sup_left h⟩,h,⟨⟨z,mem_sup_right w⟩,w⟩,Subtype.ext t⟩

lemma extend (m : S.Atom a) (e : (tree d).Adj x y)
    (q : Z →* D) (lo : T₁ ≤ Z)
    (kill : ∀ g ∈ S.arm a x y, traceMap q g 1)
    (small : ∀ g, traceMap q g 1 → ∃ k ∈ S.arm a x y, agreesOn (sweep X₁ y) g k) :
    ∃ v : X₁ →* D, S.Selected x y X₁ C v ∧
      ∀ g ∈ T₁, ∀ u, traceMap v g u ↔ traceMap q g u := by
  let j : (T₁).subgroupOf X₁ →* Z :=
    { toFun := fun z => ⟨z.val.val,lo z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let _ := (normal_subgroupOf_iff_le_normalizer p.cn.1).mpr p.cn.2
  have ker (z : (T₁).subgroupOf X₁) (h : z.val ∈ C.subgroupOf X₁) : (q.comp j) z = 1 :=
    (kill _ (p.at_arm ▸ (show z.val.val ∈ C ⊓ S.K y from
      ⟨h,(show z.val.val ∈ T₁ from z.property).2⟩))).choose_spec
  obtain ⟨v,⟨agr,van⟩,_⟩ := compatible_map p.decomposition (q.comp j) ker
  refine ⟨v,⟨p.vfix,p.cn.1,.inl (p.relative m e),fun g h => ⟨mem_sup_left h,
    van (show (⟨g,mem_sup_left h⟩ : X₁) ∈ C.subgroupOf X₁ from h)⟩,?_⟩,?_⟩
  · rintro g ⟨h,w⟩
    obtain ⟨c,hc,z,hz,l⟩ := (kernel_product p.decomposition (q.comp j) v agr van ⟨g,h⟩).mp w
    obtain ⟨k,hk,u⟩ := small _ ⟨(j z).property,hz⟩
    refine ⟨c.val*k,mul_mem (show c.val ∈ C from hc) (p.low hk),?_⟩
    rw [← show c.val * z.val.val = g from congrArg Subtype.val l]
    intro a b
    rw [mul_smul,mul_smul,show z.val.val • a = k • a from u _ b]
  intro g h u
  have d := agr ⟨⟨g,mem_sup_right h⟩,h⟩
  exact ⟨fun ⟨_,w⟩ => ⟨lo h,d.symm.trans w⟩,fun ⟨_,w⟩ => ⟨mem_sup_right h,d.trans w⟩⟩
end Chosen

end Series
end
end GS
