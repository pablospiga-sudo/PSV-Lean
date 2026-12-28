module

public import PSV.SmallerBound
public import PSV.BlockChoice

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

def InductionAt (d : ℕ) :=
  ∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

namespace Chosen
variable {S} {a : LC S.Bar} {C : Subgroup S.H} {r g : S.H}
variable (p : S.Chosen a (root d) y C) (m : S.Atom a) (e : (tree d).Adj (root d) y)
variable (t : r ∈ S.holder a) (l : r • root d = y) (b : r • y = root d)
local notation "o" => root d
local notation "X₁" => S.piece a (root d) y C
local notation "T₁" => S.pin a (root d) y
local notation "E₁" => S.door a (root d) y
local notation "W₁" => S.localKer a (root d) y C
local notation "B₁" => W₁ ⊓ cj r W₁

variable {D : Type} [Group D]
local instance act₂ (n : ℕ) : MulAction ((S.term n).G × D) (Node d) :=
  firstAction _ _ _
include p e
lemma same_pair (v : (S.piece a (root d) y C) →* D)
    (kill : ∀ g ∈ C, traceMap v g 1)
    (small : ∀ g, traceMap v g 1 → ∃ k ∈ C, agreesOn (sweep X₁ y) g k) :
    ∀ᶠ i in along, SameOn (sweep X₁ y) X₁ (S.induced i v o p.vfix) ∧
      SameOn (sweep X₁ y) C (S.induced i v o p.vfix ⊓ (MonoidHom.snd _ D).ker) := by
  have l : sweep X₁ y ⊆ disk o 2 := fun _ h => (dist_eq_one_iff_adj.mpr (p.within e h)).le.trans
    (by decide : 1 ≤ 2)
  filter_upwards [S.forward_ball o 2] with i w
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro g h
    obtain ⟨b,k⟩ := w _ (p.vfix h)
    exact ⟨(b,v ⟨g,h⟩),S.induced_mem.mpr ⟨g,⟨h,rfl⟩,k⟩,fun z j => (k _ (l j)).symm⟩
  · intro g h
    obtain ⟨b,k,n⟩ := S.induced_mem.mp h
    exact ⟨b,k.choose,fun _ j => n _ (l j)⟩
  · intro g h
    obtain ⟨b,k⟩ := w _ (p.vfix (p.cn.1 h))
    exact ⟨(b,1),⟨S.induced_mem.mpr ⟨g,kill g h,k⟩,rfl⟩,fun _ j => (k _ (l j)).symm⟩
  intro g h
  obtain ⟨b,k,n⟩ := S.induced_mem.mp h.1
  rw [show g.2 = 1 from h.2] at k
  obtain ⟨u,m,t⟩ := small _ k
  exact ⟨u,m,fun _ j => (n _ (l j)).trans (t _ j)⟩

include m t l b
theorem contradiction_of_part (ih : InductionAt.{u,v} d) : False := by
  obtain ⟨D,grp,fin,v,q,_,compat,kill,small,triv⟩ := p.maps m e t l b
  let _ := grp
  let _ := fin
  let Y := sweep X₁ y
  have size := p.sizes m e
  obtain ⟨k,hk⟩ := ih Y.ncard (Nat.zero_lt_of_lt size.1) size.2 (Nat.card D) Nat.card_pos
  let _ := p.big m
  let u : Fin (k+1) ↪ C := Fin.valEmbedding.trans (Infinite.natEmbedding C)
  let A (i) := S.induced i v o p.vfix
  let R (i) := (S.approx r i,q ⟨r,reversed t l b⟩)
  let f (i) (j : Fin (k+1)) : (S.term i).G × D := (S.approx (u j).val i,1)
  have h : ∀ᶠ i in along, ∀ j, f i j ∈ A i := by
    rw [eventually_all]
    exact fun j => (S.on_finite (u j).val (S.disk_fin o 2)).mono
      fun _ w => S.induced_mem.mpr ⟨_,kill _ (u j).property,w⟩
  have sep : ∀ᶠ i in along, ∀ j w, j ≠ w → ∃ z ∈ sweep (generatedBy (A i) (R i)) o,
      f i j • z ≠ f i w • z := by
    simp only [eventually_all]
    intro j w hw
    obtain ⟨z,hz,n⟩ := p.separate m e t l b (u j) (u w) (u.injective.ne hw)
    filter_upwards [S.approximated_orbit v p.vfix (q ⟨r,reversed t l b⟩) hz,
      S.approximates (u j).val z,S.approximates (u w).val z] with i hi l r
    exact ⟨z,hi,fun e => n (l.symm.trans (e.trans r))⟩
  obtain ⟨i,edge,⟨s,t⟩,a,z⟩ := ((p.transfer_edge e t l b v q compat triv).and
    ((p.same_pair e v kill small).and (h.and sep))).exists
  have fi : Finite (A i) := by
    let _ := (S.term i).D.fin o
    let k (g : A i) : stabilizer (S.term i).G o × D :=
      (⟨g.val.1,mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp (edge.fix g.property))⟩,g.val.2)
    exact Finite.of_injective k (fun _ _ h => Subtype.ext (Prod.ext
      (congrArg (fun z => z.1.val) h) (congrArg (fun z : stabilizer (S.term i).G o × D => z.2) h)))
  exact SmallerTree.limitSize edge (MonoidHom.snd _ D) fi (p.relative m e) s t
    ((S.star_finite o).subset (p.within e)) hk (f i) a z
end Chosen

theorem no_pair (ih : InductionAt.{u,v} d) : S.NoPair := by
  by_contra h
  obtain ⟨a,m⟩ := S.atom_of_pair h
  have dpos := S.prime.two_le
  have j := c.2.2.isLt
  obtain ⟨y,e⟩ := S.label.symm ⟨0,by omega⟩
  obtain ⟨C,p⟩ := S.choose_part m (show (tree d).Adj (root d) y from e)
  obtain ⟨r,t,l,b⟩ := S.arc_in_holder m e e.symm
  exact p.contradiction_of_part m e t l b ih

def Incompatible := ∀ A B : Subgroup S.H, IsCompact (A : Set S.H) → IsCompact (B : Set S.H) →
    LocN A → LocN B → Infinite A → Infinite B → A ≤ centralizer (B : Set S.H) → False

theorem incompatible (ih : InductionAt.{u,v} d) : S.Incompatible := by
  intro A B k l n m i j
  exact S.no_pair ih A B n m k.isClosed l.isClosed (thick_of_compact k i) (thick_of_compact l j)
end Series

theorem section_six (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧ InductionAt.{u,v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible := by
  obtain ⟨d,h,b,k,f,m,c,S,r,n,_⟩ := section_five bad
  exact ⟨d,h,b,k,f,m,c,S,r,n,S.incompatible m⟩

end
end PSV
