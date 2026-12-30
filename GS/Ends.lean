module
public import GS.Chosen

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

lemma pin_flip (a : LC S.Bar) (x y : Node d) : S.pin a x y = S.pin a y x := by
  unfold pin baseFix
  rw [inf_assoc,inf_assoc,inf_comm (S.K x)]

lemma arm_flip (a : LC S.Bar) (x y : Node d) : S.arm a x y = S.arm a y x := by
  unfold arm branch
  rw [inf_assoc,inf_assoc,inf_comm (S.K x)]

lemma arm_pin (a : LC S.Bar) (x y : Node d) : S.arm a x y ≤ S.pin a x y :=
  inf_le_inf (S.branch_base a x) le_rfl

lemma pin_open (a : LC S.Bar) (x y : Node d) : IsOpen (S.pin a x y : Set S.H) :=
  ((S.holds_open _).inter (S.Kopen _).2).inter (S.Kopen _).2

lemma star_mono {A B : Subgroup S.H} (l : A ≤ B) (t : StarTransitiveAt (tree d) A x) :
    StarTransitiveAt (tree d) B x := by
  intro v w f k
  obtain ⟨g,m,b⟩ := t v w f k
  exact ⟨g,l m,b⟩

lemma sweep_size (e : (tree d).Adj x y) (l : X ≤ S.K x) :
    0 < (sweep X y).ncard ∧ (sweep X y).ncard ≤ d (colour x) := by
  have b := S.in_star e l
  exact ⟨(Set.ncard_pos ((S.star_finite x).subset b)).mpr ⟨_,sweep_self _ _⟩,
    (Set.ncard_le_ncard b (S.star_finite x)).trans_eq (Chosen.star_size (S := S) x)⟩

namespace Chosen
variable {S}
variable (p : S.Chosen a x y C)
local notation "X₁" => S.piece a x y C
include p

lemma at_pin : X₁ ⊓ S.K y = S.pin a x y :=
  le_antisymm (inf_le_inf p.up le_rfl) (le_inf le_sup_right inf_le_right)

lemma at_arm : C ⊓ S.K y = S.arm a x y :=
  le_antisymm (inf_le_inf p.high le_rfl) (le_inf p.low inf_le_right)

lemma vfix : X₁ ≤ S.K x := p.up.trans inf_le_right

lemma big (m : S.Atom a) : Infinite C := by
  by_contra! h
  obtain ⟨k,mk,ne,u,v,w⟩ := kill_thin (S.wing_big m.1)
    ((near_open (S.Kopen x).2).and ((near_open (S.Kopen y).2).and (finite_thin (Set.finite_coe_iff.mp h))))
  exact ne (w (p.low ⟨⟨mk,u⟩,v⟩))

lemma smaller (m : S.Atom a) (e : (tree d).Adj x y) (l : Y ≤ S.baseFix a y) :
    (sweep X₁ y).ncard + (sweep Y x).ncard < d (colour x) + d (colour y) := by
  have j := S.sweep_size e p.vfix
  have k := S.sweep_size e.symm (l.trans inf_le_right)
  rcases k.2.lt_or_eq with u|u
  · omega
  have h := Set.eq_of_subset_of_ncard_le (S.in_star e.symm (l.trans inf_le_right))
    (le_of_eq ((star_size (S := S) y).trans u.symm)) (S.star_finite y)
  have f := sweep_trans h.ge (l.trans inf_le_right)
  have t := p.proper m e (S.star_mono (l.trans inf_le_left) f)
  omega
end Chosen

lemma arm_normal (a : LC S.Bar) (x y : Node d) :
    S.pin a x y ≤ normalizer (S.arm a x y : Set S.H) :=
  fun _ m => norm_inf (S.branch_norm _ _ m.1) (le_normalizer m.2)

/-- With no active element at the second endpoint, a single fixed neighbour
forces the entire star to be fixed. -/
lemma silent (h : ¬ S.ActiveMark a y) (e : (tree d).Adj x y) (m : g ∈ S.arm a x y) :
    ∀ z, (tree d).Adj y z → g • z = z := by
  intro z f
  by_contra ne
  exact h ⟨g,⟨m.1.1,m.2⟩,m.1.1.1,mem_stabilizer_iff.mp m.2,
    ⟨x,e.symm,mem_stabilizer_iff.mp m.1.2⟩,z,f,ne⟩

lemma silent_normal (h : ¬ S.ActiveMark a y) (e : (tree d).Adj x y) :
    S.baseFix a y ≤ normalizer (S.arm a x y : Set S.H) := by
  intro k u
  have step (b : S.H) (n : b ∈ S.baseFix a y) : cj b (S.arm a x y) ≤ S.arm a x y := by
    rintro _ ⟨g,m,rfl⟩
    have r := (mem_normalizer_iff.mp (S.branch_norm _ _ n) g).mp ⟨m.1.1,m.2⟩
    refine ⟨⟨r.1,mem_stabilizer_iff.mpr ?_⟩,r.2⟩
    change (b*g*b⁻¹) • x = x
    rw [mul_smul,mul_smul,S.silent h e m _ (S.adj_move (inv_mem n.2) e.symm),smul_inv_smul]
  exact norm_of_cj (step k u) (step _ (inv_mem u))

end Series
end
end GS
