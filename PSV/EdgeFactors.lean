module

public import PSV.Moving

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

variable (o : Node d) (A : Subgroup S.H)

def edgeFactors (t : ℕ) (x y : Node d) : Set (Subgroup S.H) :=
  {F | ∃ g : S.H, (g • o ∈ disk x t ∨ g • o ∈ disk y t) ∧
    F = cj g A ⊓ (S.B x t ⊓ S.B y t)}

def plane (t : ℕ) (x y : Node d) := sSup (S.edgeFactors o A t x y)
def edgePart (t : ℕ) (x y : Node d) := S.plane o A t x y ⊓ S.B x (t+1)

lemma plane_swap (t : ℕ) (x y : Node d) : S.plane o A t x y = S.plane o A t y x := by
  unfold plane edgeFactors
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq,or_comm,inf_comm (S.B x t) (S.B y t)]

lemma plane_move_le (g : S.H) (t : ℕ) (x y : Node d) :
    cj g (S.plane o A t x y) ≤ S.plane o A t (g • x) (g • y) := by
  apply cj_sup_le
  rintro _ ⟨k,p,rfl⟩
  apply le_sSup
  refine ⟨g*k,?_,?_⟩
  · have eq (z : Node d) : (g*k) • o ∈ disk (g • z) t ↔ k • o ∈ disk z t := by
      rw [mul_smul]
      change (tree d).dist (g.val z) (g.val (k • o)) ≤ t ↔ (tree d).dist z (k • o) ≤ t
      rw [S.tree_distance]
    exact (or_congr (eq x) (eq y)).mpr p
  · rw [cj_inf,cj_inf,S.Bmove,S.Bmove,cj_mul]

lemma plane_move (g : S.H) (t : ℕ) (x y : Node d) :
    cj g (S.plane o A t x y) = S.plane o A t (g • x) (g • y) := by
  apply le_antisymm (S.plane_move_le o A g t x y)
  have f := cj_mono g (S.plane_move_le o A g⁻¹ t (g • x) (g • y))
  rwa [cj_cancel,inv_smul_smul,inv_smul_smul] at f

lemma edgePart_move (g : S.H) (t : ℕ) (x y : Node d) :
    cj g (S.edgePart o A t x y) = S.edgePart o A t (g • x) (g • y) := by
  unfold edgePart
  rw [cj_inf,S.plane_move,S.Bmove]

variable {o A}
lemma factors_finite (n : Inside (S.K o) A) (t : ℕ) (x y : Node d) :
    (S.edgeFactors o A t x y).Finite := by
  choose r hr using S.everywhere o
  let f (z : Node d) := cj (r z) A ⊓ (S.B x t ⊓ S.B y t)
  apply (((S.disk_fin x t).union (S.disk_fin y t)).image f).subset
  rintro _ ⟨g,hg,rfl⟩
  have m : (r (g • o))⁻¹*g ∈ S.K o := mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_eq_iff,hr])
  have e := cj_id (n.2 m)
  have p := congrArg (cj (r (g • o))) e
  rw [← cj_mul,mul_inv_cancel_left] at p
  exact ⟨_,hg,by unfold f;rw [← p]⟩

lemma factor_norm (n : Inside (S.K o) A) {F : Subgroup S.H}
    (m : F ∈ S.edgeFactors o A t x y) : Inside (S.B x t ⊓ S.B y t) F := by
  obtain ⟨g,hg,rfl⟩ := m
  have a := n.conj g
  rw [cj_stab] at a
  refine ⟨inf_le_right,fun k mk => norm_inf (a.2 (mem_stabilizer_iff.mpr ?_)) (le_normalizer mk)⟩
  exact hg.elim ((in_ball.mp mk.1).2 _) ((in_ball.mp mk.2).2 _)

lemma factor_center (n : Inside (S.K o) A) (b : Ab A)
    (ne : S.edgePart o A t x y ≠ ⊥) : mid (S.edgePart o A t x y) ≠ ⊥ := by
  have sub : S.plane o A t x y ≤ S.B x t :=
    sSup_le fun _ m => (S.factor_norm n m).1.trans inf_le_left
  refine center_factors (U := S.B x t ⊓ S.B y t) (S.factors_finite n t x y)
    (fun _ m => ⟨S.factor_norm n m,?_⟩) inf_le_left
    (fun _ h => norm_inf (le_normalizer h) ((S.Bnorm x _).2 (ball_stab (sub h)))) ne
  obtain ⟨g,_,rfl⟩ := m
  exact ab_mono inf_le_left (ab_cj b g)

lemma factor_comm (e : (tree d).Adj x y) (n : Inside (S.K o) A) (l : A ≤ S.B o t)
    {g : S.H} (v : g • o ∈ disk x t) :
    ⁅cj g A,S.B x (t+1)⁆ ≤ S.edgePart o A t x y := by
  have a := n.conj g
  rw [cj_stab] at a
  have k := cj_mono g l
  rw [S.Bmove] at k
  have p : cj g A ⊓ (S.B x t ⊓ S.B y t) ≤ S.plane o A t x y :=
    le_sSup (show _ ∈ S.edgeFactors o A t x y from ⟨g,Or.inl v,rfl⟩)
  apply commutator_le.mpr
  intro b hb r hr
  have u : b ∈ S.K x := mem_stabilizer_iff.mpr ((in_ball.mp (k hb)).2 x
    (by rw [dist_comm]; exact v))
  have w : r ∈ S.K (g • o) :=
    mem_stabilizer_iff.mpr ((in_ball.mp (ball_sub (Nat.le_succ t) hr)).2 _ v)
  have z := comm_of_norm ((S.Bnorm x (t+1)).2 u) hr
  exact ⟨p ⟨comm_in hb (a.2 w),ball_sub (Nat.le_succ _) z,S.Bshift e z⟩,z⟩
end Series
end
end PSV

