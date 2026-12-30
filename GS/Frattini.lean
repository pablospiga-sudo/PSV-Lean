module
public import GS.Balls

/-! Frattini's argument at the endpoint opposite a moving radical.
All subgroups in the conclusion are in the original group. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}


theorem frattini [Finite H] [Fact q.Prime] (n : Inside H K) (dvd : q ∣ Nat.card K) :
    ∃ T : Subgroup G, T ≤ K ∧ IsPGroup q T ∧ T ≠ ⊥ ∧
      H ≤ (normalizer (T : Set G) ⊓ H) ⊔ K := by
  let B := K.subgroupOf H
  let _ : B.Normal := (normal_subgroupOf_iff_le_normalizer n.1).mpr n.2
  let P : Sylow q B := default
  have div : q ∣ Nat.card B := by
    rwa [Nat.card_congr (subgroupOfEquivOfLe n.1).toEquiv]
  let R := P.toSubgroup.map B.subtype
  let T := R.map H.subtype
  have eq : B.map H.subtype = K := (subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr n.1)
  have incl : T ≤ K := (Subgroup.map_mono (map_subtype_le P.toSubgroup)).trans_eq eq
  refine ⟨T,incl,(P.isPGroup.map B.subtype).map H.subtype,?_,?_⟩
  · intro h
    have r := (R.map_eq_bot_iff_of_injective H.subtype_injective).mp h
    exact P.ne_bot_of_dvd_card div ((P.toSubgroup.map_eq_bot_iff_of_injective
      B.subtype_injective).mp r)
  have t := congrArg (Subgroup.map H.subtype) (Sylow.normalizer_sup_eq_top P)
  rw [Subgroup.map_sup,Subgroup.map_top,range_subtype,eq] at t
  exact t.ge.trans (sup_le_sup (le_inf (le_normalizer_map H.subtype) (map_subtype_le _)) le_rfl)

namespace Data
variable (D : Data Γ A d) [A.Normal]
include D

lemma frattini_star [Fact q.Prime] (y : V) (dvd : q ∣ Nat.card (ballKernel Γ A y 2)) :
    ∃ T : Subgroup G, T ≤ ballKernel Γ A y 2 ∧ IsPGroup q T ∧ T ≠ ⊥ ∧
      StarTransitiveAt Γ (normalizer (T : Set G)) y := by
  let _ := D.fin y
  let H := stabilizer G y
  let B := ballKernel Γ A y 2
  have u : Inside H B := ⟨ball_stab,D.ball_norm y 2⟩
  obtain ⟨T,t,f,ne,l⟩ := frattini u dvd
  refine ⟨T,t,f,ne,?_⟩
  intro v w hv hw
  obtain ⟨g,m,_,gw⟩ := D.star_in y (le_refl H) v w hv hw
  let N := normalizer (T : Set G) ⊓ H
  have j : g ∈ (↑(N ⊔ B) : Set G) := l m
  rw [coe_mul_of_left_le_normalizer_right N B (inf_le_right.trans u.2)] at j
  obtain ⟨a,ma,b,mb,rfl⟩ := j
  refine ⟨a,ma.1,mem_stabilizer_iff.mp ma.2,?_⟩
  rwa [mul_smul,(in_ball.mp mb).2 v ((dist_eq_one_iff_adj.mpr hv).le.trans (by decide))] at gw

end Data
end GS
