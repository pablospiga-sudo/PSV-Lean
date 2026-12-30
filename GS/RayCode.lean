module

public import GS.SectionNine

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

abbrev RootGroup (T : Term.{v} d h c) := ends T.G d

instance rootFinite (T : Term.{v} d h c) : Finite (RootGroup T) := by
  let _ := T.D.fin (anchorAt d false)
  let e : RootGroup T ≤ stabilizer T.G (anchorAt d false) := inf_le_left
  exact Finite.of_injective (Subgroup.inclusion e) (Subgroup.inclusion_injective e)

abbrev Codes (T : Term.{v} d h c) (i : ℕ) :=
  tier T (here d c i) (T.r-i+1) ⧸ (tier T (here d c i) (T.r-i)).subgroupOf (tier T (here d c i) (T.r-i+1))

variable {T : Term.{v} d h c}

lemma lower_fixes (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) :
    tier T (here d c i) (T.r-i) ≤ ballKernel (tree d) T.A (p.path 0) 1 := by
  have t : δ (here d c i) (p.path 0) = i := by
    rw [← p.anchor,dist_comm,path_dist p hd hi (Nat.zero_le _) hi,Nat.sub_zero]
  generalize e : T.r-i = m
  cases m with
  | zero => exact bot_le
  | succ m =>
    rw [tier_eq T (here d c i) (by omega : m ≤ T.r)]
    exact (T.D.layer_ball (by omega : m ≤ T.r)).trans (T.D.ball_le (by omega))

lemma at_end (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) (g : RootGroup T) :
    δ (here d c i) (g.val • p.path T.r) = T.r-i := by
  exact (congrArg (fun x => δ x (g.val • p.path T.r)) (end_fixed g.property (parity c.1 i)).symm).trans
    ((T.D.dist _ _ _).trans (by change δ (here d c i) _ = _;rw [← p.anchor,path_dist p hd hi hi le_rfl]))

def Success (p : Sample T i) (g : RootGroup T) :=
  Critical (tree d) T.A c.2.2.val T.r (p.path 0) (g.val • p.path T.r)

lemma success_of_move (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) (g : RootGroup T)
    {z : T.G} (w : z ∈ Block (tree d) T.A c.2.2.val T.r (g.val • p.path T.r))
    (ns : z ∉ ballKernel (tree d) T.A (p.path 0) 1) : Success p g := by
  refine ⟨le_antisymm ?_ ?_,fun le => ns (le w)⟩
  · have d0 : δ (p.path 0) (here d c i) = i := by
      rw [← p.anchor,path_dist p hd hi (Nat.zero_le _) hi,Nat.sub_zero]
    apply (T.D.conn.dist_triangle (v:=(here d c i))).trans
    rw [d0,at_end p hd hi g];omega
  · by_contra! h
    exact ns (T.D.ball_le (by rw [dist_comm];omega :
      δ (g.val • p.path T.r) (p.path 0) + 1 ≤ T.r) (T.D.block_ball w))

lemma same_code {G : Type v} [Group G] {U : Subgroup G} (a g z : G)
    (n : a⁻¹ ∈ normalizer (U : Set G)) (h : (a*z*a⁻¹)⁻¹ * (g*z*g⁻¹) ∈ U) :
    z⁻¹ * ((a⁻¹*g)*z*(a⁻¹*g)⁻¹) ∈ U := by
  convert (mem_normalizer_iff.mp n _).mp h using 1
  group

/-- One local mover suffices. Equal codes give a successful relative rotation. -/
lemma ray_code (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) (hr : 1 ≤ T.r) :
    ∃ f : RootGroup T → Codes T i, ∀ a g, f a = f g → Success p (a⁻¹*g) := by
  obtain ⟨_,_,_,_,z,w,ns⟩ := T.D.critical_mover p.crit hr
  let B := tier T (here d c i) (T.r-i+1)
  let U := tier T (here d c i) (T.r-i)
  have w' (g : RootGroup T) := T.D.layer_push g.val _ _ _ _ (cj_in g.val w)
  have v (g : RootGroup T) : g.val*z*g.val⁻¹ ∈ B := by
    unfold B;rw [tier_eq T (here d c i) (Nat.sub_le _ _)]
    exact T.D.layers_from (by rw [at_end p hd hi g,add_zero]) (w' g)
  let b (g : RootGroup T) : B := ⟨_,v g⟩
  refine ⟨fun g => ↑(b g),fun a g e => success_of_move p hd hi _ (w' _) ?_⟩
  have u : a.val⁻¹ ∈ normalizer (U : Set T.G) := by
    unfold U;generalize T.r-i = m
    cases m with
    | zero =>
      apply mem_normalizer_iff.mpr
      intro b
      simp [tier,inv_mul_eq_iff_eq_mul,mul_assoc]
    | succ m => exact tier_normal T (here d c i) m (mem_stabilizer_iff.mpr (end_fixed (a⁻¹ : RootGroup T).property _))
  have y := lower_fixes p hd hi (same_code a.val g.val z u
    (QuotientGroup.eq.mp e : (b a)⁻¹ * b g ∈ U.subgroupOf B))
  intro h
  exact ns ((ballKernel (tree d) T.A (p.path 0) 1).inv_mem_iff.mp
    (((ballKernel (tree d) T.A (p.path 0) 1).mul_mem_cancel_right h).mp y))

end PathLaw
end
end GS
