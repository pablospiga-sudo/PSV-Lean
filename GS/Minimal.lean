module
public import GS.Critical

/-! The two base cases and the minimal counterexample. Quantification
over all fixed index bounds is needed in the marked-subtree step. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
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
  obtain ⟨m,le,⟨l⟩⟩ := D.label x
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




lemma leaf [A.Normal] [FaithfulSMul G V] (e : Γ.Adj x y)
    (l : Γ.neighborSet x ≃ Fin 1) : ballKernel Γ A y 1 = ⊥ := by
  have t : stabilizer G x ≤ stabilizer G y := by
    intro g m
    have q := (D.act g _ _).mp e
    rw [mem_stabilizer_iff.mp m] at q
    exact mem_stabilizer_iff.mpr (congrArg Subtype.val
      (l.injective (Subsingleton.elim (l ⟨_,q⟩) (l ⟨_,e⟩))))
  exact D.stop e.symm _ (ball_arc e.symm) (D.ball_norm _ _) (t.trans (D.ball_norm _ _))

lemma leaf_bound [A.Normal] [A.FiniteIndex] [FaithfulSMul G V] {h : ℕ} (le : A.index ≤ h)
    (e : Γ.Adj x y) (l : Γ.neighborSet x ≃ Fin 1) :
    Nat.card (edge G x y) ≤ radiusBound d h 1 := by
  let _ := D.fin y
  apply (card_sub (show edge G x y ≤ stabilizer G y from inf_le_right)).trans
  have t := D.fixed_radius index_ne_zero le y 1
  rwa [D.leaf e l,relIndex_bot_left] at t

end Data

def total (s : Degrees) := s false + s true
def InductionAt (s : Degrees) : Prop :=
  ∀ t : Degrees, (∀ i, 0 < t i) → total t < total s →
    ∀ h : ℕ, 0 < h → BoundAt.{v} t h

lemma both_positive {s : Degrees} {h : ℕ} (hp : ∀ i, 0 < s i)
    (bad : ¬ BoundAt.{v} s h) : ∀ i, 2 ≤ s i := by
  intro i
  by_contra! hsmall
  have one : s i = 1 := by have := hp i;omega
  apply bad
  refine ⟨radiusBound (cap s) h 1,?_⟩
  intro K _ _ _ B n k l D a b e
  have alt : colour a = i ∨ colour b = i := by rw [flip e];cases colour a <;> cases i <;> simp
  rcases alt with c|c
  · have u := D.pair a
    rw [c,one] at u
    exact D.toData.leaf_bound l e u.choose
  have u := D.pair b
  rw [c,one] at u
  rw [show edge K a b = edge K b a from inf_comm _ _]
  exact D.toData.leaf_bound l e.symm u.choose

lemma large_cap {s : Degrees} {h : ℕ} (bad : ¬ BoundAt.{v} s h) : 3 ≤ cap s := by
  by_contra! l
  apply bad
  refine ⟨1,?_⟩
  intro K _ _ _ B n k u D a b e
  exact (Subgroup.card_eq_one.mpr (D.toData.small_arc (by omega) e)).le

theorem minimal (bad : ¬ TreeBound.{v}) : ∃ s h, (∀ i, 2 ≤ s i) ∧ 3 ≤ cap s ∧ 0 < h ∧
    ¬ BoundAt.{v} s h ∧ InductionAt.{v} s := by
  classical
  have ex : ∃ m : ℕ, ∃ s : Degrees, total s = m ∧ (∀ i, 0 < s i) ∧
      ∃ h : ℕ, 0 < h ∧ ¬ BoundAt.{v} s h := by
    unfold TreeBound at bad
    push Not at bad
    obtain ⟨s,a,h,k,u⟩ := bad
    exact ⟨_,s,rfl,a,h,k,u⟩
  obtain ⟨s,t,a,h,k,u⟩ := Nat.find_spec ex
  refine ⟨s,h,both_positive a u,large_cap u,k,u,?_⟩
  intro j hj l n hn
  by_contra v
  exact (l.trans_eq t).not_ge (Nat.find_min' ex ⟨j,rfl,hj,n,hn,v⟩)

end GS
