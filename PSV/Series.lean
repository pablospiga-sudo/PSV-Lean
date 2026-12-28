module

public import PSV.BallLift
public import PSV.SectionTwo

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {d h n : ℕ} {c : PairCode d}

structure Term (d h : ℕ) (c : PairCode d) where
  G : Type v
  [grp : Group G]
  [act : MulAction G (Node d)]
  [faith : FaithfulSMul G (Node d)]
  [trans : IsPretransitive G (Node d)]
  A : Subgroup G
  [normal : A.Normal]
  [fi : A.FiniteIndex]
  idx : A.index ≤ h
  D : Data (tree d) A d
  r : ℕ
  L : Last (tree d) A r
  P : EdgeP (tree d) A c.2.2.val

attribute [instance] Term.grp Term.act Term.faith Term.trans Term.normal Term.fi

def Mark (T : Term d h c) (l : (tree d).neighborSet (root d) ≃ Fin d) : Prop :=
  (starHom T.D.act (root d) l).range = c.1 ∧
  (T.A.subgroupOf (stabilizer T.G (root d))).map (starHom T.D.act (root d) l) = c.2.1

def Large (T : Term d h c) (n : ℕ) : Prop :=
  n+2 ≤ T.r ∧ n < Nat.card (stabilizer T.G (root d)) ∧
    n < Nat.card (ballKernel (tree d) T.A (root d) 0)

structure Series (d h : ℕ) (c : PairCode d) where
  term : ℕ → Term.{v} d h c
  label : (tree d).neighborSet (root d) ≃ Fin d
  mark : ∀ n, Mark (term n) label
  big : ∀ n, Large (term n) n
  prime : c.2.2.val.Prime
  pair : Relative c.1 c.2.1

theorem on_tree (w : Witness.{u,v} d h n c) :
    ∃ (T : Term.{v} d h c), ∃ l, Mark T l ∧ Large T n := by
  classical
  obtain ⟨V,G,g,a,f,t,Γ,A,k,j,le,D,x,l,r,b,b',hr,L,m,m',P⟩ := w
  obtain ⟨π,C,hπ⟩ := universal (fun y => (D.label y).some.symm) x
  subst x
  let _ := C.faith (G := G) D.conn
  let _ := C.transitive D.act
  have eq := C.down_index D.act D.conn A
  let _ : (upstairs A π).FiniteIndex := finiteIndex_iff.mpr (eq ▸ (index_ne_zero (H := A)))
  let T : Term.{v} d h c :=
    { G := lifts G π, A := upstairs A π, idx := eq.le.trans le, D := C.data D,
      r := r, L := C.last D (by omega) L, P := C.prime D P }
  have e := C.local_images D.act A (root d) l
  exact ⟨T,(C.star _).trans l,⟨e.1.trans m,e.2.trans m'⟩,hr,
    b.trans_eq (Nat.card_congr (C.stabilizerIso D.act (root d)).toEquiv).symm,
    b'.trans_eq (Nat.card_congr (C.ballIso D (root d) 0).toEquiv).symm⟩

theorem common_tree (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧
      (∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k) ∧
      ∃ c : PairCode d, Nonempty (Series.{v} d h c) := by
  classical
  obtain ⟨d,h,b,hp,f,m,c,r,p,t⟩ := minimal_family bad
  choose i hi w using t
  choose T l mark size using fun n => on_tree (w n)
  let _ := Fintype.ofEquiv (Fin d) (l 0).symm
  obtain ⟨e,inf⟩ := Finite.exists_infinite_fiber l
  have u : ∀ n : ℕ, ∃ a, l a = e ∧ n < a := fun n =>
    (show Set.Infinite (l ⁻¹' {e}) from Set.infinite_coe_iff.mp inf).exists_gt n
  choose j he hj using u
  refine ⟨d,h,b,hp,f,m,c,⟨⟨fun n => T (j n),e,fun n => (he n) ▸ mark (j n),?_,p,r⟩⟩⟩
  intro n
  obtain ⟨a,z,y⟩ := size (j n)
  have l' := (hj n).trans (hi (j n))
  exact ⟨by omega,l'.trans z,l'.trans y⟩

end PSV
