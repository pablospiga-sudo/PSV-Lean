module

public import PSV.EdgeFactors

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
namespace Series
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {o : Node d} {A : Subgroup S.H}
structure Pivot (o : Node d) (A : Subgroup S.H) (t : ℕ) : Prop where
  inside : Inside (S.K o) A
  ab : Ab A
  pos : 1 ≤ t
  deep : A ≤ S.B o t
  moves : ∃ a ∈ A, ∃ u, (tree d).dist o u = t ∧ S.ActiveAt a u

lemma part_norm (p : S.Pivot o A t) (e : (tree d).Adj x y) :
    S.K x ≤ normalizer (S.edgePart o A t x y : Set S.H) := by
  let L := S.edgePart o A t x y
  let N := normalizer (L : Set S.H)
  obtain ⟨a,ma,u,hu,k⟩ := p.moves
  have tr : StarTransitiveAt (tree d) N x := by
    refine S.star_force k _ fun g hg => ?_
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

lemma part_unique (p : S.Pivot o A t) (e : (tree d).Adj x y) (f : (tree d).Adj x z) :
    S.edgePart o A t x y = S.edgePart o A t x z := by
  obtain ⟨g,_,m,n⟩ := S.Hstar x _ _ e f
  have h := cj_id (S.part_norm p e (mem_stabilizer_iff.mpr m))
  rwa [S.edgePart_move,m,n,eq_comm] at h

lemma part_near (p : S.Pivot o A t) (e : (tree d).Adj x y) (f : (tree d).Adj u w) :
    NearEq (S.edgePart o A t u w) (S.edgePart o A t x y) := by
  refine spread (regular_tree d).connected (x := x)
    (P := fun z => ∀ v, (tree d).Adj z v →
      NearEq (S.edgePart o A t z v) (S.edgePart o A t x y)) ?_ ?_ u w f
  · intro v h
    rw [S.part_unique p h e]
    exact Eventually.of_forall fun _ => Iff.rfl
  intro z v h ih q l
  rw [S.part_unique p l h.symm]
  refine NearEq.trans ?_ (ih v h)
  filter_upwards [near_open (S.Bopen z (t+1)).2,near_open (S.Bopen v (t+1)).2] with g a b
  unfold edgePart
  rw [S.plane_swap o A t v z]
  exact and_congr Iff.rfl (iff_of_true b a)

lemma exclude_pivot (p : S.Pivot o A t) : False := by
  obtain ⟨a,ma,x,hx,k⟩ := p.moves
  obtain ⟨y,e,_⟩ := k.2.2.1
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
      ((near_open (S.Bopen x (t+1)).2).mono fun _ hb => (mem_centralizer_iff.mp (m ma) _ hb).symm)
    have l : a ∈ S.B o 1 ⊓ delta S.H := ⟨ball_sub p.pos (p.deep ma),q⟩
    rw [S.delta_B,Subgroup.mem_bot] at l
    obtain ⟨w,_,v⟩ := k.2.2.2
    exact v (by rw [l,one_smul])
  have loc : LocN L := (near_open (S.Kopen x).2).mono fun _ m => S.part_norm p e m
  have le : L ≤ S.B x 1 := inf_le_right.trans (ball_sub (Nat.le_add_left _ _))
  have inf : ¬ Thin L := not_thin loc (eq_bot_iff.mpr
    ((inf_le_inf_right _ le : L ⊓ delta S.H ≤ S.B x 1 ⊓ delta S.H).trans_eq (S.delta_B x))) ne
  have inv (g : S.H) : NearEq (cj g L) L := by
    unfold L
    rw [S.edgePart_move]
    exact S.part_near p e ((S.H_act g _ _).mp e)
  apply S.factor_center p.inside p.ab ne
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
end PSV

