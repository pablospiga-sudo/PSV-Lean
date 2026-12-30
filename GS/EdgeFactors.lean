module

public import GS.Moving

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

variable (o : Node d) (A : Subgroup S.H)

/-- All factors are taken in the ball at y. This makes the product independent
of the choice of neighbour x, including in the absence of edge inversions. -/
def edgeFactors (t : ℕ) (y : Node d) : Set (Subgroup S.H) :=
  {F | ∃ g : S.H, g • o ∈ disk y (t+1) ∧ F = cj g A ⊓ S.B y (t+1)}

def plane (t : ℕ) (y : Node d) := sSup (S.edgeFactors o A t y)
def edgePart (t : ℕ) (x y : Node d) := S.plane o A t y ⊓ S.B x (t+2)

lemma plane_move_le (g : S.H) (t : ℕ) (y : Node d) :
    cj g (S.plane o A t y) ≤ S.plane o A t (g • y) := by
  apply cj_sup_le
  rintro _ ⟨k,p,rfl⟩
  apply le_sSup
  refine ⟨g*k,?_,?_⟩
  · rw [mul_smul]
    change (tree d).dist (g.val y) (g.val (k • o)) ≤ t+1
    rw [S.tree_distance]
    exact p
  · rw [cj_inf,S.Bmove,cj_mul]

lemma plane_move (g : S.H) (t : ℕ) (y : Node d) :
    cj g (S.plane o A t y) = S.plane o A t (g • y) := by
  apply le_antisymm (S.plane_move_le o A g t y)
  have f := cj_mono g (S.plane_move_le o A g⁻¹ t (g • y))
  rwa [cj_cancel,inv_smul_smul] at f

lemma edgePart_move (g : S.H) (t : ℕ) (x y : Node d) :
    cj g (S.edgePart o A t x y) = S.edgePart o A t (g • x) (g • y) := by
  unfold edgePart
  rw [cj_inf,S.plane_move,S.Bmove]

variable {o A}
lemma factors_finite (n : Inside (S.K o) A) (t : ℕ) (y : Node d) :
    (S.edgeFactors o A t y).Finite := by
  classical
  have reps (z : Node d) : ∃ g : S.H, colour z = colour o → g • o = z := by
    by_cases v : colour z = colour o
    · obtain ⟨g,r⟩ := S.H_trans o z v
      exact ⟨g,fun _ => r⟩
    exact ⟨1,fun t => (v t).elim⟩
  choose r hr using reps
  let f (z : Node d) := cj (r z) A ⊓ S.B y (t+1)
  apply ((S.disk_fin y (t+1)).image f).subset
  rintro _ ⟨g,hg,rfl⟩
  have m : (r (g • o))⁻¹*g ∈ S.K o := mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_eq_iff,hr _ (S.H_keep g o)])
  have e := cj_id (n.2 m)
  have p := congrArg (cj (r (g • o))) e
  rw [← cj_mul,mul_inv_cancel_left] at p
  exact ⟨_,hg,by unfold f;rw [← p]⟩

lemma factor_norm (n : Inside (S.K o) A) {F : Subgroup S.H}
    (m : F ∈ S.edgeFactors o A t y) : Inside (S.B y (t+1)) F := by
  obtain ⟨g,hg,rfl⟩ := m
  have a := n.conj g
  rw [cj_stab] at a
  refine ⟨inf_le_right,fun k mk => norm_inf (a.2 (mem_stabilizer_iff.mpr ?_)) (le_normalizer mk)⟩
  exact (in_ball.mp mk).2 _ hg

lemma factor_center (e : (tree d).Adj x y) (n : Inside (S.K o) A) (b : Ab A)
    (ne : S.edgePart o A t x y ≠ ⊥) : mid (S.edgePart o A t x y) ≠ ⊥ := by
  have sub : S.plane o A t y ≤ S.B x t :=
    sSup_le fun _ m => (S.factor_norm n m).1.trans (S.Bshift e.symm)
  refine center_factors (U := S.B y (t+1)) (S.factors_finite n t y)
    (fun _ m => ⟨S.factor_norm n m,?_⟩) inf_le_left
    (fun _ h => norm_inf (le_normalizer h) ((S.Bnorm x _).2 (ball_stab (sub h)))) ne
  obtain ⟨g,_,rfl⟩ := m
  exact ab_mono inf_le_left (ab_cj b g)

lemma factor_comm (e : (tree d).Adj x y) (n : Inside (S.K o) A) (l : A ≤ S.B o t)
    {g : S.H} (v : g • o ∈ disk x t) :
    ⁅cj g A,S.B x (t+2)⁆ ≤ S.edgePart o A t x y := by
  have a := n.conj g
  rw [cj_stab] at a
  have k := cj_mono g l
  rw [S.Bmove] at k
  have h : g • o ∈ disk y (t+1) := by
    have q : (tree d).dist y (g • o) ≤ (tree d).dist y x + (tree d).dist x (g • o) :=
      (biregular_tree d).connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.symm] at q
    change (tree d).dist x (g • o) ≤ t at v
    change (tree d).dist y (g • o) ≤ t+1
    omega
  have p : cj g A ⊓ S.B y (t+1) ≤ S.plane o A t y :=
    le_sSup (show _ ∈ S.edgeFactors o A t y from ⟨g,h,rfl⟩)
  apply commutator_le.mpr
  intro b hb r hr
  have u : b ∈ S.K x := mem_stabilizer_iff.mpr ((in_ball.mp (k hb)).2 x
    (by rw [dist_comm]; exact v))
  have w : r ∈ S.K (g • o) :=
    mem_stabilizer_iff.mpr ((in_ball.mp (ball_sub (Nat.le_add_right t 2) hr)).2 _ v)
  have z := comm_of_norm ((S.Bnorm x (t+2)).2 u) hr
  exact ⟨p ⟨comm_in hb (a.2 w),S.Bshift e z⟩,z⟩
end Series
end
end GS
