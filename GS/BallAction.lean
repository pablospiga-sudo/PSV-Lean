module

public import GS.SectionThree

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Series
open Module
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) (x : Node d)

/-- The subgroup B₁(x) inside H, with the H₀ condition included. -/
def ballOne : Subgroup S.H where
  carrier := S.neighbourhood x 1
  one_mem' := ⟨S.H₀.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨S.H₀.mul_mem ha.1 hb.1,fun y hy => ?_⟩
    change a.val (b.val y) = y
    rw [hb.2 y hy,ha.2 y hy]
  inv_mem' := by
    intro a ha
    refine ⟨S.H₀.inv_mem ha.1,fun y hy => ?_⟩
    exact a.val.symm_apply_eq.mpr (ha.2 y hy).symm

theorem mem_ballOne (a : S.H) : a ∈ S.ballOne x ↔ a ∈ S.neighbourhood x 1 := Iff.rfl

def ballIncl : S.ballOne x →* S.H₀ where
  toFun a := ⟨a.val.val,a.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma fixes_point (a : S.ballOne x) : (S.ballIncl x a).val x = x :=
  a.property.2 x (by simp [disk])

def onW (t : ℕ) (a : S.ballOne x) : MulAut (S.W x t) :=
  (S.W x t).normalizerMonoidHom ⟨_,S.norm_at (S.fixes_point x a) t⟩

def incW (t : ℕ) (z : S.W x t) : S.space := ⟨z.val,S.W_space x t z.property⟩

lemma onW_eq (t : ℕ) (a : S.ballOne x) (z : S.W x t) :
    S.incW x t (S.onW x t a z) = S.action (S.ballIncl x a) (S.incW x t z) :=
  Subtype.ext (S.rank_action (S.fixes_point x a) t z)

lemma incW_injective (t : ℕ) : Function.Injective (S.incW x t) :=
  fun _ _ e => Subtype.ext (congrArg (fun z : S.space => z.val) e)


def ballAction (t : ℕ) : S.ballOne x →* MulAut (S.W x t) where
  toFun := S.onW x t
  map_one' := by
    apply MulEquiv.ext
    intro z
    change S.onW x t 1 z = z
    apply S.incW_injective x t
    rw [S.onW_eq,map_one,map_one]
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro z
    change S.onW x t (a*b) z = S.onW x t a (S.onW x t b z)
    apply S.incW_injective x t
    rw [S.onW_eq,S.onW_eq,S.onW_eq,map_mul,map_mul]
    rfl

def linearize (p : ℕ) (Y : Type v) [CommGroup Y] [Module (ZMod p) (Additive Y)] :
    MulAut Y →* Module.End (ZMod p) (Additive Y) where
  toFun a := AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive a.toMonoidHom)
  map_one' := by apply LinearMap.ext; intro z; rfl
  map_mul' _ _ := by apply LinearMap.ext; intro z; rfl

def linAct (p : ℕ) {Y : Type v} [CommGroup Y] [Module (ZMod p) (Additive Y)]
    {G : Type u} [Group G] (f : G →* MulAut Y) :=
  (linearize p Y).comp f

def ballRep (t : ℕ) :=
  let _ := (S.elementary x t).group
  let _ : Module (ZMod c.2.2.val) (Additive (S.W x t)) := (S.elementary x t).vector
  linAct c.2.2.val (Y := ↥(S.W x t)) (G := ↥(S.ballOne x)) (S.ballAction x t)

lemma ball_rank (t : ℕ) (a : S.ballOne x) :
    let _ := (S.elementary x t).group
    let _ : Module (ZMod c.2.2.val) (Additive (S.W x t)) := (S.elementary x t).vector
    finrank (ZMod c.2.2.val) (LinearMap.range (S.ballRep x t a - 1)) =
      S.rankAt (S.fixes_point x a) t := by
  rfl

end Series
end
end GS
