module
public import GS.SmallerBound
public import GS.Reduction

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

namespace Chosen
variable {S}
variable (p : S.Chosen a x y C)
local notation "X₁" => S.piece a x y C
variable {D : Type} [Group D]
local instance act₂ (n : ℕ) : MulAction ((S.term n).G × D) (Node d) :=
  firstAction _ _ _
include p

theorem contradiction_of_part (m : S.Atom a) (e : (tree d).Adj x y)
    (act : S.ActiveMark a x) (other : S.Other a x y Y) (ih : InductionAt.{v} d) : False := by
  obtain ⟨D,grp,fin,v,q,B,tx,ty,compat⟩ := p.maps m e act other
  let _ := grp
  let _ := fin
  let L := (sweep X₁ y).ncard
  let R := (sweep Y x).ncard
  have pos : ∀ i, 0 < degrees L R i := by
    rintro (_|_)
    · exact (S.sweep_size e tx.fix).1
    exact (S.sweep_size e.symm ty.fix).1
  have sm : total (degrees L R) < total d := by
    have r := p.smaller m e other.up
    have k : d (colour x) + d (colour y) = total d := by
      rw [flip e,total];cases colour x <;> simp [add_comm]
    exact r.trans_eq k
  have b : GraphAt.{0,v} (degrees L R) (Nat.card D) :=
    graph_of_tree (ih _ pos sm _ Nat.card_pos)
  obtain ⟨k,hk⟩ := b
  let _ := p.big m
  let u : Fin (L*k+1) ↪ C := Fin.valEmbedding.trans (Infinite.natEmbedding C)
  let A (i) := S.induced i v x tx.fix
  let W (i) := S.induced i q y ty.fix
  let f (i) (j : Fin (L*k+1)) : (S.term i).G × D := (S.approx (u j).val i,1)
  have h : ∀ᶠ i in along, ∀ j, f i j ∈ A i := by
    rw [eventually_all]
    exact fun j => (S.on_finite (u j).val (S.disk_fin x 3)).mono
      fun _ w => S.induced_mem.mpr ⟨_,tx.kill _ (u j).property,w⟩
  have sep : ∀ᶠ i in along, ∀ j w, j ≠ w → ∃ z ∈ patch (A i) (W i) x y,
      f i j • z ≠ f i w • z := by
    simp only [eventually_all]
    intro j w hw
    obtain ⟨z,hz,n⟩ := p.separate m e act other (u j) (u w) (u.injective.ne hw)
    filter_upwards [S.approximated_patch v q tx.fix ty.fix hz,
      S.approximates (u j).val z,S.approximates (u w).val z] with i hi l r
    exact ⟨z,hi,fun e => n (l.symm.trans (e.trans r))⟩
  obtain ⟨i,edge,⟨s,t⟩,⟨s',t'⟩,a,z⟩ := ((S.transfer_edge e tx.fix ty.fix compat).and
    ((tx.same_pair e).and ((ty.same_pair e.symm).and (h.and sep)))).exists
  exact Domain.limitSize edge (MonoidHom.snd _ D) (S.induced_finite i tx.fix) (S.induced_finite i ty.fix)
    tx.pair ty.pair s t s' t' ((S.star_finite x).subset (S.in_star e tx.fix))
    ((S.star_finite y).subset (S.in_star e.symm ty.fix)) hk (f i) a z
end Chosen

theorem no_pair (ih : InductionAt.{v} d) : S.NoPair := by
  by_contra h
  obtain ⟨a,m⟩ := S.atom_of_pair h
  obtain ⟨x,g,b,r⟩ := S.wing_active m.1
  have act : S.ActiveMark a x := ⟨g,⟨b,mem_stabilizer_iff.mpr r.2.1⟩,r⟩
  obtain ⟨y,e⟩ := S.near_node x
  obtain ⟨C,p⟩ := S.choose_part m act e
  obtain ⟨Y,o⟩ := S.other_exists m e
  exact p.contradiction_of_part m e act o ih

def Incompatible := ∀ A B : Subgroup S.H, IsCompact (A : Set S.H) → IsCompact (B : Set S.H) →
    LocN A → LocN B → Infinite A → Infinite B → A ≤ centralizer (B : Set S.H) → False

theorem incompatible (ih : InductionAt.{v} d) : S.Incompatible := by
  intro A B k l n m i j
  exact S.no_pair ih A B n m k.isClosed l.isClosed (thick_of_compact k i) (thick_of_compact l j)
end Series

theorem section_six (bad : ¬ TreeBound.{v}) :
    ∃ d h, 0 < h ∧ ¬ BoundAt.{v} d h ∧ InductionAt.{v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible := by
  obtain ⟨d,h,k,f,m,c,S,r,n,_⟩ := section_five bad
  exact ⟨d,h,k,f,m,c,S,r,n,S.incompatible m⟩

end
end GS
