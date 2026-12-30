module
public import GS.Door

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

variable {D : Type} [Group D]

structure Matched (x y : Node d) (X Y : Subgroup S.H) (v : X →* D) (q : Y →* D) : Prop where
  agree : ∀ g : S.H, g • x = x → g • y = y → ∀ u, traceMap v g u ↔ traceMap q g u
  deepX : ∀ g, (∀ z ∈ disk x 3, g • z = z) → traceMap v g 1
  deepY : ∀ g, (∀ z ∈ disk y 3, g • z = z) → traceMap q g 1

lemma match_pin (m : S.Atom a) (e : (tree d).Adj x y) (act : S.ActiveMark a x)
    {v : X →* D} {q : Y →* D} {f : Z →* D}
    (fx : X ≤ S.baseFix a x) (fy : Y ≤ S.baseFix a y)
    (dx : ∀ g ∈ S.pin a x y, ∀ u, traceMap v g u ↔ traceMap f g u)
    (dy : ∀ g ∈ S.pin a x y, ∀ u, traceMap q g u ↔ traceMap f g u)
    (k : ∀ g ∈ S.deepFix y, traceMap f g 1) : S.Matched x y X Y v q := by
  constructor
  · intro g gx gy u
    have r (j : g ∈ S.pin a x y) := (dx _ j u).trans (dy _ j u).symm
    exact ⟨fun h => (r ⟨fx h.choose,mem_stabilizer_iff.mpr gy⟩).mp h,
      fun h => (r ⟨⟨(fy h.choose).1,mem_stabilizer_iff.mpr gx⟩,mem_stabilizer_iff.mpr gy⟩).mpr h⟩
  · intro g t
    have l : g ∈ S.deepFix y := (mem_fixingSubgroup_iff _).mpr
      (fun z hz => t z (disk_nest e.symm 2 hz))
    exact (dx g (S.deep_pin m e act l) 1).mpr (k g l)
  intro g t
  have l : g ∈ S.deepFix y := (mem_fixingSubgroup_iff _).mpr
    (fun z hz => t z (Nat.le_succ_of_le hz))
  exact (dy g (S.deep_pin m e act l) 1).mpr (k g l)

lemma cut_action {f : Z →* D}
    (k : ∀ g, traceMap f g 1 ↔ g ∈ S.arm a x y ⊔ S.deepFix y)
    {U : Set (Node d)} (l : U ⊆ disk y 2) :
    ∀ g, traceMap f g 1 → ∃ b ∈ S.arm a x y, agreesOn U g b := by
  intro g m
  obtain ⟨b,hb,r,hr,rfl⟩ := factor_right (inf_le_right.trans (S.deep_normal y)) ((k g).mp m)
  exact ⟨b,hb,fun _ h => by rw [mul_smul,(mem_fixingSubgroup_iff _).mp hr _ (l h)]⟩

namespace Chosen
variable {S}
variable (p : S.Chosen a x y C)
local notation "X₁" => S.piece a x y C
local notation "T₁" => S.pin a x y
include p

theorem maps (m : S.Atom a) (e : (tree d).Adj x y)
    (act : S.ActiveMark a x) (other : S.Other a x y Y) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (v : X₁ →* D) (q : Y →* D) (B : Subgroup S.H),
      S.Selected x y X₁ C v ∧ S.Selected y x Y B q ∧ S.Matched x y X₁ Y v q := by
  have starsX : sweep X₁ y ⊆ disk y 2 :=
    fun z h => disk_nest e 1 (dist_eq_one_iff_adj.mpr (p.within e h)).le
  have starsY : sweep Y x ⊆ disk y 2 := fun z h =>
    Nat.le_succ_of_le (dist_eq_one_iff_adj.mpr (S.in_star e.symm (other.up.trans inf_le_right) h)).le
  rcases other with ⟨B,r,rfl⟩|⟨no,rfl⟩
  · obtain ⟨D,grp,fin,f,k⟩ := S.quotient_at m e act le_rfl inf_le_right (S.arm_normal a x y)
    let _ := grp
    let _ := fin
    have kill (g) (l : g ∈ S.arm a x y) := (k g).mpr (mem_sup_left l)
    obtain ⟨v,u,d₁⟩ := p.extend m e f le_rfl kill (S.cut_action k starsX)
    obtain ⟨q,w,d₂⟩ := r.extend m e.symm f (S.pin_flip a y x).le
      (by rw [S.arm_flip a y x];exact kill)
      (by rw [S.arm_flip a y x];exact S.cut_action k starsY)
    rw [S.pin_flip a y x] at d₂
    exact ⟨D,grp,fin,v,q,B,u,w,S.match_pin m e act p.up r.up d₁ d₂
      (fun g h => (k g).mpr (mem_sup_right h))⟩
  have sub : T₁ ≤ S.baseFix a y := (S.pin_flip a x y).le.trans inf_le_left
  obtain ⟨D,grp,fin,f,k⟩ := S.quotient_at m e act sub inf_le_right (S.silent_normal no e)
  let _ := grp
  let _ := fin
  obtain ⟨v,u,d₁⟩ := p.extend m e f sub (fun g l => (k g).mpr (mem_sup_left l)) (S.cut_action k starsX)
  have w : S.Selected y x (S.baseFix a y) ⊥ f := by
    refine ⟨inf_le_right,bot_le,.inr rfl,?_,?_⟩
    · rintro g h
      rw [mem_bot.mp h]
      exact ⟨one_mem _,map_one f⟩
    intro g h
    obtain ⟨b,l,r⟩ := S.cut_action k starsY g h
    refine ⟨1,one_mem _,fun z hz => ?_⟩
    rw [one_smul,r z hz]
    exact S.silent no e l z (S.in_star e.symm inf_le_right hz)
  exact ⟨D,grp,fin,v,f,⊥,u,w,S.match_pin m e act p.up le_rfl d₁
    (fun _ _ _ => Iff.rfl) (fun g h => (k g).mpr (mem_sup_right h))⟩
end Chosen

end Series
end
end GS
