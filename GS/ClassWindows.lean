module

public import GS.Recurrent

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section

namespace PathLaw
variable {G : Type v} [Group G] {A B H U V : Subgroup G} {x y : G}

lemma comm_right_factor {b : G} (h : y*b = b*y) : ⁅x*b,y⁆ = ⁅x,y⁆ := by
  simp only [commutatorElement_def,mul_inv_rev]
  rw [mul_assoc x b y,← h,← mul_assoc x y b,mul_assoc (x*y) b,← mul_assoc b,mul_inv_cancel,one_mul]

lemma comm_codes (_ha : x ∈ A) (hz : y ∈ B) (cu : U ≤ centralizer (B : Set G))
    (cv : V ≤ centralizer (A : Set G)) {a z : G} (h : a ∈ A)
    (e : x⁻¹*a ∈ U) (f : y⁻¹*z ∈ V) : ⁅x,y⁆ = ⁅a,z⁆ := by
  have p := comm_right_factor (x:=x) (mem_centralizer_iff.mp (cu e) y hz)
  have q := comm_right_factor (x:=y) (mem_centralizer_iff.mp (cv f) a h)
  simp only [mul_inv_cancel_left] at p q
  rw [← p,← commutatorElement_inv,← q,commutatorElement_inv]

lemma comm_class [Finite A] [Finite B] (na : H ≤ normalizer (A : Set G))
    (nb : H ≤ normalizer (B : Set G)) (ha : x ∈ A) (hz : y ∈ B)
    (cu : U ≤ centralizer (B : Set G)) (cv : V ≤ centralizer (A : Set G)) :
    cl H ⁅x,y⁆ ≤ U.relIndex A * V.relIndex B := by
  classical
  rw [cl_is_class,relIndex,relIndex,index_eq_card,index_eq_card,← Nat.card_prod]
  let C := {b : G // ∃ g ∈ H, g* ⁅x,y⁆ *g⁻¹ = b}
  have t (b : C) := b.property
  let g (b : C) := (t b).choose
  let a (b : C) : A := ⟨g b*x*(g b)⁻¹,
    (mem_normalizer_iff.mp (na (t b).choose_spec.1) _).mp ha⟩
  let z (b : C) : B := ⟨g b*y*(g b)⁻¹,
    (mem_normalizer_iff.mp (nb (t b).choose_spec.1) _).mp hz⟩
  have eq (b : C) : ⁅(a b).val,(z b).val⁆ = b.val :=
    (map_commutatorElement (MulAut.conj (g b)) x y).symm.trans (t b).choose_spec.2
  refine Nat.card_le_card_of_injective (fun b : C => (↑(a b),↑(z b))) ?_
  intro b c e
  apply Subtype.ext
  rw [← eq,← eq c]
  exact comm_codes (U:=U) (V:=V) (a b).property (z b).property cu cv (a c).property
    (QuotientGroup.eq.mp (congrArg Prod.fst e) : (a b)⁻¹ * a c ∈ U.subgroupOf A)
    (QuotientGroup.eq.mp (congrArg Prod.snd e) : (z b)⁻¹ * z c ∈ V.subgroupOf B)
end PathLaw
end
end GS
