module

public import PSV.Critical
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

namespace Data
variable (D : Data Γ A d)
include D

lemma small_star (hd : d ≤ 2) (e : Γ.Adj x y) (f : Γ.Adj x z) {g : G}
    (gx : g • x = x) (gy : g • y = y) : g • z = z := by
  by_cases k : z = y
  · exact k.symm ▸ gy
  obtain ⟨l⟩ := D.label x
  obtain ⟨b⟩ := offStar_equiv e l
  have t := (D.act g _ _).mp f
  rw [gx] at t
  have n : g • z ≠ y := fun h => k ((MulAction.toPerm g).injective (h.trans gy.symm))
  let a : offStar Γ x y := ⟨g • z,t,n⟩
  let c : offStar Γ x y := ⟨z,f,k⟩
  have r : b a = b c := Fin.ext (by have := (b a).isLt; have := (b c).isLt; omega)
  exact congrArg Subtype.val (b.injective r)

lemma small_arc [FaithfulSMul G V] (hd : d ≤ 2) (e : Γ.Adj x y) :
    stabilizer G x ⊓ stabilizer G y = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have travel {a b : V} (w : Γ.Walk a b) :
      ∀ {c}, Γ.Adj a c → g • a = a → g • c = c → g • b = b := by
    induction w with
    | nil => exact fun _ ga _ => ga
    | cons h _ ih =>
      exact fun ha ga gc => ih h.symm (D.small_star hd ha h ga gc) ga
  apply mem_bot.mpr
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro z
  obtain ⟨w⟩ := D.conn x z
  exact (travel w e (mem_stabilizer_iff.mp hg.1) (mem_stabilizer_iff.mp hg.2)).trans
    (one_smul G z).symm


theorem low_valency [FaithfulSMul G V] (pos : 0 < d) (hd : d ≤ 2) (x : V) :
    Nat.card (stabilizer G x) ≤ d := by
  obtain ⟨l⟩ := D.label x
  obtain ⟨y,e⟩ := l.symm ⟨0,pos⟩
  have b := relIndex_mul_card (stabilizer G y) (stabilizer G x)
  rw [D.small_arc hd e.symm,card_bot,mul_one] at b
  exact b.ge.trans (D.subdegree e)
end Data

def BoundedAt (d h : ℕ) : Prop :=
  ∃ b : ℕ, ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
    [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V) (A : Subgroup G),
    A.Normal → A.FiniteIndex → A.index ≤ h → Data Γ A d →
    ∀ x : V, Nat.card (stabilizer G x) ≤ b

abbrev PairCode (d : ℕ) :=
  Subgroup (Equiv.Perm (Fin d)) × Subgroup (Equiv.Perm (Fin d)) × Fin (d+1)

def Witness (d h n : ℕ) (c : PairCode d) : Prop :=
  ∃ (V : Type u) (G : Type v) (_ : Group G) (_ : MulAction G V)
    (_ : FaithfulSMul G V) (_ : IsPretransitive G V) (Γ : SimpleGraph V)
    (A : Subgroup G) (_ : A.Normal) (_ : A.FiniteIndex) (_ : A.index ≤ h)
    (D : Data Γ A d) (x : V) (l : Γ.neighborSet x ≃ Fin d) (r : ℕ),
      n < Nat.card (stabilizer G x) ∧ n < Nat.card (ballKernel Γ A x 0) ∧
      n+2 ≤ r ∧ Last Γ A r ∧ (starHom D.act x l).range = c.1 ∧
      (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) = c.2.1 ∧
      EdgeP Γ A c.2.2.val

lemma above (d h n : ℕ) (hd : 0 < d) (bad : ¬ BoundedAt.{u,v} d h) :
    ∃ c : PairCode d, Relative c.1 c.2.1 ∧ c.2.2.val.Prime ∧ Witness.{u,v} d h n c := by
  classical
  unfold BoundedAt at bad
  push Not at bad
  obtain ⟨V,G,g,a,f,t,Γ,A,k,j,le,D,x,b⟩ := bad (n + h*n + radiusBound d h (n+2+1))
  obtain ⟨l,rel⟩ := D.pair x
  obtain ⟨y,e⟩ := l.symm ⟨0,hd⟩
  obtain ⟨r,big,L⟩ := D.large_radius index_ne_zero le e
    (show radiusBound d h (n+2+1) < Nat.card (stabilizer G x) by omega)
  obtain ⟨p,hp,pd,P⟩ := D.common_prime L (by omega)
  have size : n < Nat.card (ballKernel Γ A x 0) := by
    by_contra! contra
    have := (D.order_zero x index_ne_zero le).trans (Nat.mul_le_mul_left h contra)
    omega
  exact ⟨⟨(starHom D.act x l).range, (A.subgroupOf (stabilizer G x)).map (starHom D.act x l),
    ⟨p,by omega⟩⟩,rel,hp,V,G,g,a,f,t,Γ,A,k,j,le,D,x,l,r,by omega,size,big,L,rfl,rfl,P⟩

theorem minimal_family (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧
      (∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k) ∧
      ∃ c : PairCode d, Relative c.1 c.2.1 ∧ c.2.2.val.Prime ∧
        ∀ n : ℕ, ∃ m > n, Witness.{u,v} d h m c := by
  classical
  have ex : ∃ d : ℕ, 0 < d ∧ ∃ h : ℕ, 0 < h ∧ ¬ BoundedAt.{u,v} d h := by
    by_contra! no
    apply bad
    intro d h hd hh
    obtain ⟨b,t⟩ := no d hd h hh
    exact ⟨b,fun V G _ _ _ _ Γ conn fin act A na fj le pair =>
      t V G Γ A na fj le ⟨conn,act,pair,fin⟩⟩
  let d := Nat.find ex
  obtain ⟨hd,h,hh,F⟩ := Nat.find_spec ex
  have big : 3 ≤ d := by
    by_contra! t
    apply F
    exact ⟨d,fun _ _ _ _ _ _ _ _ _ _ _ D => D.low_valency hd (by omega)⟩
  refine ⟨d,h,big,hh,F,?_,?_⟩
  · intro j hj l k hk
    exact Classical.byContradiction (fun n => Nat.find_min ex l ⟨hj,k,hk,n⟩)
  choose c hc using fun n => above d h n hd F
  obtain ⟨z,inf⟩ := Finite.exists_infinite_fiber c
  have unb : ∀ n : ℕ, ∃ m, c m = z ∧ n < m := fun n =>
    (show Set.Infinite (c ⁻¹' {z}) from Set.infinite_coe_iff.mp inf).exists_gt n
  obtain ⟨i,rfl,_⟩ := unb 0
  refine ⟨c i,(hc i).1,(hc i).2.1,fun n => ?_⟩
  obtain ⟨m,e,t⟩ := unb n
  exact ⟨m,t,e ▸ (hc m).2.2⟩

end PSV
