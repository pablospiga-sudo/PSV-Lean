module
public import GS.Minimal

/-! Failure of the bound yields a sequence on a *fixed* tree.
We pass to a common prime and two common types for the ends of a
critical path. Local images will be read off from the finite tests
at each vertex. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z


abbrev PairCode (d : Degrees) := Bool × Bool × Fin (cap d + 1)

structure Term (d : Degrees) (h : ℕ) (c : PairCode d) where
  G : Type v
  [grp : Group G]
  [act : MulAction G (Node d)]
  [faith : FaithfulSMul G (Node d)]
  A : Subgroup G
  [normal : A.Normal]
  [fi : A.FiniteIndex]
  idx : A.index ≤ h
  full : TreeData d A
  r : ℕ
  L : Last (tree d) A r
  P : EdgeP (tree d) A c.2.2.val
  critical : ∃ x u, Critical (tree d) A c.2.2.val r x u ∧ colour x = c.1 ∧ colour u = c.2.1

attribute [instance] Term.grp Term.act Term.faith Term.normal Term.fi

variable {d : Degrees} {h n : ℕ} {c : PairCode d}

theorem Term.D (T : Term d h c) : Data (tree d) T.A (cap d) := T.full.toData

def Large (T : Term d h c) (n : ℕ) : Prop :=
  n+4 ≤ T.r ∧ n < Nat.card (stabilizer T.G (root d)) ∧
    n < Nat.card (ballKernel (tree d) T.A (root d) 0)

structure Series (d : Degrees) (h : ℕ) (c : PairCode d) where
  term : ℕ → Term.{v} d h c
  big : ∀ n, Large (term n) n
  prime : c.2.2.val.Prime
  pos : ∀ i, 2 ≤ d i
  high : 3 ≤ cap d

theorem Series.br (S : Series d h c) : Branch (tree d) :=
  (S.term 0).full.branch S.pos

theorem above (n : ℕ) (bad : ¬ BoundAt.{v} d h) :
    ∃ c : PairCode d, c.2.2.val.Prime ∧ ∃ T : Term.{v} d h c, Large T n := by
  classical
  unfold BoundAt at bad
  push Not at bad
  obtain ⟨G,g,a,f,A,k,j,le,F,x,y,e,b⟩ := bad (radiusBound (cap d) h (n+4+1))
  let D := F.toData
  let _ := D.fin x
  have high := b.trans_le (card_sub (show edge G x y ≤ stabilizer G x from inf_le_left))
  obtain ⟨r,big,L⟩ := D.large_radius index_ne_zero le e high
  obtain ⟨p,hp,pd,P⟩ := D.common_prime L (by omega)
  let _ := Fact.mk hp
  obtain ⟨v,u,m⟩ := D.critical_exists L (by omega) P
  let c : PairCode d := (colour v,colour u,⟨p,by omega⟩)
  let T : Term.{v} d h c :=
    { G := G, A := A, idx := le, full := F, r := r, L := L, P := P,
      critical := ⟨v,u,m,rfl,rfl⟩ }
  let _ := D.fin (root d)
  have size : n < Nat.card (ballKernel (tree d) A (root d) 0) := by
    apply lt_of_lt_of_le _ (D.lower L (root d) 0)
    exact lt_of_le_of_lt (by omega : n ≤ r+1-0) (Nat.lt_two_pow_self)
  exact ⟨c,hp,T,big,size.trans_le (card_sub ball_stab),size⟩

theorem common_tree (bad : ¬ TreeBound.{v}) :
    ∃ d h, 0 < h ∧ ¬ BoundAt.{v} d h ∧ InductionAt.{v} d ∧
      ∃ c : PairCode d, Nonempty (Series.{v} d h c) := by
  classical
  obtain ⟨d,h,b,k,hp,f,m⟩ := minimal bad
  choose c hc using fun n => GS.above n f
  obtain ⟨z,inf⟩ := Finite.exists_infinite_fiber c
  have unb : ∀ n : ℕ, ∃ i, c i = z ∧ n < i := fun n =>
    (show Set.Infinite (c ⁻¹' {z}) from Set.infinite_coe_iff.mp inf).exists_gt n
  obtain ⟨i,rfl,_⟩ := unb 0
  have many (n : ℕ) : ∃ T : Term.{v} d h (c i), Large T n := by
    obtain ⟨j,e,t⟩ := unb n
    have q := (hc j).2
    rw [e] at q
    obtain ⟨T,a,l,u⟩ := q
    exact ⟨T,by omega,t.trans l,t.trans u⟩
  choose T size using many
  exact ⟨d,h,hp,f,m,c i,⟨⟨T,size,(hc i).1,b,k⟩⟩⟩

end GS
