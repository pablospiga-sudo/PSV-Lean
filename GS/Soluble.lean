module

public import GS.EdgeFactors

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {o : Node d} {A : Subgroup S.H}
structure Pivot (o : Node d) (A : Subgroup S.H) (t : ℕ) : Prop where
  inside : Inside (S.K o) A
  ab : Ab A
  pos : 1 ≤ t
  deep : A ≤ S.B o t
  moves : ∃ a ∈ A, ∃ u, (tree d).dist o u = t ∧ S.ActiveAt a u

def Pivot.active (_p : S.Pivot o A t) (x : Node d) : Prop :=
  ∃ a ∈ A, ∃ u, (tree d).dist o u = t ∧ S.ActiveAt a u ∧ colour x = colour u

lemma Pivot.shift (p : S.Pivot o A t) (m : p.active S x) (t : colour y = colour x) : p.active S y := by
  obtain ⟨a,b,c,d,e,f⟩ := m
  exact ⟨a,b,c,d,e,t.trans f⟩

lemma part_norm (p : S.Pivot o A t) (act : p.active S x) (e : (tree d).Adj x y) :
    S.K x ≤ normalizer (S.edgePart o A t x y : Set S.H) := by
  let L := S.edgePart o A t x y
  let N := normalizer (L : Set S.H)
  obtain ⟨a,ma,u,hu,k,ty⟩ := act
  have tr : StarTransitiveAt (tree d) N x := by
    refine S.star_force k _ ty fun g hg => ?_
    have f : g • o ∈ disk x t := by
      rw [← hg]
      change (tree d).dist (g.val u) (g.val o) ≤ t
      rw [S.tree_distance,dist_comm,hu]
    have r := S.factor_comm e p.inside p.deep f
    have le : cj g A ≤ N :=
      norm_of_comm fun _ m _ b => commutator_le.mp r _ m _ b.2
    exact le (cj_in g ma)
  intro g mg
  have gx := mem_stabilizer_iff.mp mg
  have ey := (S.H_act g _ _).mp e
  rw [gx] at ey
  obtain ⟨b,mb,bx,by'⟩ := tr y _ e ey
  have m : b⁻¹*g ∈ N := norm_iff.mpr (by
    unfold L
    rw [S.edgePart_move,mul_smul,mul_smul,gx,← by',← bx,inv_smul_smul,inv_smul_smul,bx])
  simpa using N.mul_mem mb m

lemma part_unique (p : S.Pivot o A t) (act : p.active S x) (e : (tree d).Adj x y) (f : (tree d).Adj x z) :
    S.edgePart o A t x y = S.edgePart o A t x z := by
  obtain ⟨g,_,m,n⟩ := S.Hstar x _ _ e f
  have h := cj_id (S.part_norm p act e (mem_stabilizer_iff.mpr m))
  rwa [S.edgePart_move,m,n,eq_comm] at h

lemma part_near (p : S.Pivot o A t) (act : p.active S x)
    (e : (tree d).Adj x y) (f : (tree d).Adj u w) (ty : colour u = colour x) :
    NearEq (S.edgePart o A t u w) (S.edgePart o A t x y) := by
  let R (z : Node d) := ∀ v, (tree d).Adj z v →
      NearEq (S.edgePart o A t z v) (S.edgePart o A t x y)
  have init : R x := by
    intro v h
    rw [S.part_unique p act h e]
    exact Eventually.of_forall fun _ => Iff.rfl
  refine spread (biregular_tree d).connected (x := x)
    (P := fun z => (colour z = colour x → R z) ∧
        (colour z ≠ colour x → ∀ v, (tree d).Adj z v → R v))
    ⟨fun _ => init,fun h => (h rfl).elim⟩ ?_ u |>.1 ty w f
  rintro z v h ⟨a,b⟩
  have j := flip h
  constructor
  · intro l
    exact b (by rw [← l,j]; simp) v h
  intro l q k r i
  have zz : colour z = colour x := by
    rw [j] at l
    revert l
    cases colour z <;> cases colour x <;> decide
  have qt : colour q = colour x := ((flip k).trans (flip h.symm).symm).trans zz
  rw [S.part_unique p (p.shift S act qt) i k.symm]
  refine NearEq.trans ?_ (a zz v h)
  filter_upwards [near_open (S.Bopen z (t+2)).2,near_open (S.Bopen q (t+2)).2] with g g₁ g₂
  exact and_congr Iff.rfl (iff_of_true g₂ g₁)

lemma exclude_pivot (p : S.Pivot o A t) : False := by
  obtain ⟨a,ma,x,hx,k⟩ := p.moves
  obtain ⟨y,e,_⟩ := k.2.2.1
  have act : p.active S x := ⟨a,ma,x,hx,k,rfl⟩
  let L := S.edgePart o A t x y
  have ne : L ≠ ⊥ := by
    intro he
    have f : (1 : S.H) • o ∈ disk x t := by
      rw [one_smul]
      change (tree d).dist x o ≤ t
      rw [dist_comm,hx]
    have m := S.factor_comm e p.inside p.deep f
    rw [cj_one,show S.edgePart o A t x y = ⊥ from he,le_bot_iff,
      commutator_eq_bot_iff_le_centralizer] at m
    have q : a ∈ delta S.H := delta_iff.mpr
      ((near_open (S.Bopen x (t+2)).2).mono fun _ hb => (mem_centralizer_iff.mp (m ma) _ hb).symm)
    have l : a ∈ S.B o 1 ⊓ delta S.H := ⟨ball_sub p.pos (p.deep ma),q⟩
    rw [S.delta_B,Subgroup.mem_bot] at l
    obtain ⟨w,_,v⟩ := k.2.2.2
    exact v (by rw [l,one_smul])
  have loc : LocN L := (near_open (S.Kopen x).2).mono fun _ m => S.part_norm p act e m
  have le : L ≤ S.B x 1 := inf_le_right.trans (ball_sub (Nat.le_add_left _ _))
  have inf : ¬ Thin L := not_thin loc (eq_bot_iff.mpr
    ((inf_le_inf_right _ le : L ⊓ delta S.H ≤ S.B x 1 ⊓ delta S.H).trans_eq (S.delta_B x))) ne
  have inv (g : S.H) : NearEq (cj g L) L := by
    unfold L
    rw [S.edgePart_move]
    exact S.part_near p act e ((S.H_act g _ _).mp e) (S.H_keep g x)
  apply S.factor_center e p.inside p.ab ne
  refine eq_bot_iff.mpr (le_trans ?_ (S.quiet_ball x inf inv).le)
  exact fun _ m => ⟨le m.1,qc_iff.mpr (Eventually.of_forall fun _ h =>
    (mem_centralizer_iff.mp m.2 _ h).symm)⟩

/-- The argument also works for subgroups which are not closed. -/
theorem no_soluble (l : A ≤ S.B x 1) (n : LocN A) (s : Group.IsSolvable A) : A = ⊥ := by
  by_contra ne
  obtain ⟨E,k,h,e,b⟩ := abelian_last n ne s
  have j := k.trans l
  have r : ¬Thin E := not_thin h (eq_bot_iff.mpr
    ((inf_le_inf_right _ j : E ⊓ delta S.H ≤ S.B x 1 ⊓ delta S.H).trans_eq (S.delta_B x))) e
  obtain ⟨F,u,v,z,i⟩ := (S.Kopen x).mid_normal h b r j (S.Bnorm x 1)
  obtain ⟨t,pt,lt,m⟩ := S.deep_active u v
  exact S.exclude_pivot (show S.Pivot x F t from ⟨i,z,pt,lt,m⟩)
end Series
end
end GS
