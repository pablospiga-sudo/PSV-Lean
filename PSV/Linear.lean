module

public import PSV.Steps
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}

structure Elementary (p : ℕ) (H : Subgroup G) : Prop where
  central : H ≤ centralizer (H : Set G)
  power : ∀ a ∈ H, a^p = 1

namespace Elementary
variable (E : Elementary p H)

@[instance_reducible] def group (E : Elementary p H) : CommGroup H :=
  { (inferInstance : Group H) with
    mul_comm := fun a b => Subtype.ext (mem_centralizer_iff.mp (E.central b.property) _ a.property) }

noncomputable abbrev vector (E : Elementary p H) :
    let _ := E.group
    Module (ZMod p) (Additive H) :=
  let _ := E.group
  AddCommGroup.zmodModule (fun a =>
    show a.toMul ^ p = (1 : H) from Subtype.ext (E.power _ a.toMul.property))

noncomputable def dim (E : Elementary p H) :=
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  Module.finrank (ZMod p) (Additive H)

noncomputable def difference (E : Elementary p H) {a : G} (n : a ∈ normalizer (H : Set G)) :
    let _ := E.group
    let _ : Module (ZMod p) (Additive H) := E.vector
    Additive H →ₗ[ZMod p] Additive H :=
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  let c := H.normalizerMonoidHom ⟨a,n⟩
  AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive c.toMonoidHom) - LinearMap.id

noncomputable def movementRank (E : Elementary p H) {a : G} (n : a ∈ normalizer (H : Set G)) :=
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  Module.finrank (ZMod p) (LinearMap.range (E.difference n))

lemma size [Fact p.Prime] [Finite H] (E : Elementary p H) : Nat.card H = p^E.dim := by
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  let _ : Module.Finite (ZMod p) (Additive H) := Module.Finite.of_finite (R := ZMod p) (M := Additive H)
  have e := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) inferInstance inferInstance E.vector
    (Module.Finite.of_finite)
  rw [Nat.card_zmod] at e
  exact e

lemma difference_fix (E : Elementary p H) {a : G} (n : a ∈ normalizer (H : Set G)) (b : H) :
    let _ := E.group
    let _ : Module (ZMod p) (Additive H) := E.vector
    Additive.ofMul b ∈ LinearMap.ker (E.difference n) ↔ b.val ∈ centralizer ({a} : Set G) := by
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  rw [LinearMap.mem_ker, difference,LinearMap.sub_apply,sub_eq_zero,LinearMap.id_apply,
    mem_centralizer_singleton_iff]
  change H.normalizerMonoidHom ⟨a,n⟩ b = b ↔ _
  rw [Subtype.ext_iff]
  change a * b.val * a⁻¹ = b.val ↔ b.val * a = a * b.val
  rw [mul_inv_eq_iff_eq_mul,eq_comm]

theorem class_power [Fact p.Prime] [Finite H] (E : Elementary p H)
    {a : G} (n : a ∈ normalizer (H : Set G)) : cl H a = p ^ E.movementRank n := by
  let _ := E.group
  let _ : Module (ZMod p) (Additive H) := E.vector
  let _ : Module.Finite (ZMod p) (Additive H) := Module.Finite.of_finite (R := ZMod p) (M := Additive H)
  let f := E.difference n
  let C := (centralizer ({a} : Set G)).subgroupOf H
  let e : C ≃ LinearMap.ker f :=
    { toFun := fun b => ⟨Additive.ofMul b.val,(E.difference_fix n b.val).mpr b.property⟩
      invFun := fun z => ⟨z.val.toMul,(E.difference_fix n z.val.toMul).mp z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥C))
  change C.index * Nat.card C = p^Module.finrank (ZMod p) (LinearMap.range f) * Nat.card C
  have t := Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker f)
  rw [Nat.card_zmod] at t
  rw [index_mul_card, Nat.card_congr e,t,← pow_add, LinearMap.finrank_range_add_finrank_ker]
  exact E.size

end Elementary
end PSV
