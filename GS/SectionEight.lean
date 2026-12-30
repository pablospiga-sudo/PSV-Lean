module

public import GS.Windows

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample

lemma ball_images (k : ℕ) :
    ∀ᶠ n in along,
      Set.range (fun g : ends (S.term n).G d => fun z : bothDisks d k => g.val • z.val) =
      Set.range (fun g : Joint S => fun z : bothDisks d k => (S.rho g.val) • z.val) := by
  have co (b : Bool) : anchorAt d b ∈ bothDisks d k := in_both b (by simp [GS.Series.disk])
  have t : bothDisks d k ⊆ disk (anchorAt d false) (k+1) := by
    rintro z (h|h)
    · exact Nat.le_succ_of_le h
    exact disk_nest (anchor_edge (positive_anchor S) false).symm k h
  let x := anchorAt d false
  filter_upwards [S.forward_ball x (k+1),S.back_finite x x (finite_both S k)] with n a b
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨u,h⟩ := b g.val (end_fixed g.property false)
    obtain ⟨v,rfl⟩ := S.rho_surj u
    have j : v ∈ Joint S := show S.rho v ∈ ends S.H d from
      ⟨mem_stabilizer_iff.mpr ((h _ (co false)).symm.trans (end_fixed g.property false)),
        mem_stabilizer_iff.mpr ((h _ (co true)).symm.trans (end_fixed g.property true))⟩
    exact ⟨⟨v,j⟩,funext fun z => (h _ z.property).symm⟩
  rintro _ ⟨g,rfl⟩
  have j : S.rho g.val ∈ ends S.H d := g.property
  obtain ⟨v,h⟩ := a _ j.1
  exact ⟨⟨v,mem_stabilizer_iff.mpr ((h _ (t (co false))).trans (end_fixed j false)),
    mem_stabilizer_iff.mpr ((h _ (t (co true))).trans (end_fixed j true))⟩,funext fun z => h _ (t z.property)⟩

lemma bounded_cost (x y : Node d) :
    0 < subdeg S.H x y ∧ cost S.H x y ≤ δ x y * lg (cap d) := by
  obtain ⟨n,e⟩ := (frozen S x y).exists
  let T := S.term n
  have v (z : Node d) : cost T.G x z ≤ δ x z * lg (cap d) := by
    generalize h : δ x z = t
    induction t generalizing z with
    | zero =>
      have eq := (biregular_tree d).connected.dist_eq_zero_iff.mp h
      rw [← eq,cost,subdeg,relIndex_eq_one.mpr le_rfl]
      simp [lg]
    | succ t ih =>
      obtain ⟨u,j,b⟩ := T.D.pre (show x ≠ z by intro l;simp [l] at h)
      have k := ih u (by omega)
      have l : cost T.G u z ≤ lg (cap d) := lg_mono (index_pos T _ _) (T.D.subdegree j.symm)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (cost_triangle T x u z).trans (add_le_add k l)
  unfold cost;rw [← e]
  exact ⟨index_pos T x y,v y⟩

structure Law (μ : ProbabilityMeasure (Line d)) : Prop where
  limit : Tendsto (trials S) along (𝓝 μ)
  windows : ∀ (l : Line d) (k : ℕ), Tendsto (fun n => (trials S n : Measure _).real {a | Agree k a l}) along
      (𝓝 ((μ : Measure (Line d)).real {a | Agree k a l}))
  rotation : ∀ g, MeasurePreserving (spin S g) (μ : Measure (Line d)) μ
  shifts : ∀ {R : Bool → Node d → Node d → S.H} (r : Flip R),
    MeasurePreserving (forward S r) (μ : Measure (Line d)) μ ∧ MeasurePreserving (backward S r) (μ : Measure (Line d)) μ
  stationary : ∀ {R : Bool → Node d → Node d → S.H} (r : Flip R),
    Stationary S μ (forward S r) ∧ Stationary S μ (backward S r)
  triangle : ∀ x y z : Node d, cost S.H x z ≤ cost S.H x y + cost S.H y z
  bounds : ∀ x y : Node d, 0 < subdeg S.H x y ∧ cost S.H x y ≤ δ x y * lg (cap d)
  positive : ∀ k : ℕ, (k:ℝ) / slope d ≤ ∫ l, meter S k l ∂(μ : Measure (Line d))

theorem law : ∃ μ : ProbabilityMeasure (Line d), Law S μ := by
  obtain ⟨μ,m⟩ := converge S
  exact ⟨μ,m,window_limit S m,spin_invariant S m,fun r =>
    ⟨shift_invariant S m r,reverse_invariant S m r⟩,fun r => stationary S m r,
    triangle_limit S,bounded_cost S,positive S m⟩
end PathLaw

open PathLaw MeasureTheory

theorem section_eight (bad : ¬ TreeBound.{v}) :
    ∃ d h, 0 < h ∧ ¬ BoundAt.{v} d h ∧ InductionAt.{v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible ∧
        S.FixedFinite ∧ ∃ μ : ProbabilityMeasure (Line d), Law S μ := by
  obtain ⟨d,h,k,f,m,c,S,r,n,j,p⟩ := section_seven bad
  exact ⟨d,h,k,f,m,c,S,r,n,j,p,law S⟩

end
end GS
