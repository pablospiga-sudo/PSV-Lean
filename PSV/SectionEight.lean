module

public import PSV.Windows

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace
open Sample

lemma ball_images (k : ℕ) :
    ∀ᶠ n in along,
      Set.range (fun g : stabilizer (S.term n).G (root d) => fun z : disk (root d) k => g.val • z.val) =
      Set.range (fun g : Joint S => fun z : disk (root d) k => (S.rho g.val) • z.val) := by
  have d0 : o ∈ disk o k := by simp [disk]
  filter_upwards [S.forward_ball o k,S.back_finite o o (S.disk_fin o k)] with n a b
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨u,h⟩ := b g.val (mem_stabilizer_iff.mp g.property)
    obtain ⟨v,rfl⟩ := S.rho_surj u
    have j : v ∈ Joint S := show S.rho v ∈ S.K o from mem_stabilizer_iff.mpr
      ((h o d0).symm.trans (mem_stabilizer_iff.mp g.property))
    exact ⟨⟨v,j⟩,funext fun z => (h _ z.property).symm⟩
  rintro _ ⟨g,rfl⟩
  have j : S.rho g.val ∈ S.K o := g.property
  obtain ⟨v,h⟩ := a _ j
  exact ⟨⟨v,mem_stabilizer_iff.mpr ((h o d0).trans (mem_stabilizer_iff.mp j))⟩,
    funext fun z => h _ z.property⟩


lemma bounded_cost (x y : Node d) :
    0 < subdeg S.H x y ∧ cost S.H x y ≤ δ x y * lg d := by
  obtain ⟨n,e⟩ := (frozen S x y).exists
  let T := S.term n
  have v (z : Node d) : cost T.G x z ≤ δ x z * lg d := by
    generalize h : δ x z = t
    induction t generalizing z with
    | zero =>
      have eq := (regular_tree d).connected.dist_eq_zero_iff.mp h
      rw [← eq,cost,subdeg,relIndex_eq_one.mpr le_rfl]
      simp [lg]
    | succ t ih =>
      obtain ⟨u,j,b⟩ := T.D.pre (show x ≠ z by intro l;simp [l] at h)
      have k := ih u (by omega)
      have l : cost T.G u z ≤ lg d := lg_mono (index_pos T _ _) (T.D.subdegree j.symm)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (cost_triangle T x u z).trans (add_le_add k l)
  unfold cost;rw [← e]
  exact ⟨index_pos T x y,v y⟩

structure Law (μ : ProbabilityMeasure (Line d)) : Prop where
  limit : Tendsto (trials S) along (𝓝 μ)
  windows : ∀ (l : Line d) (k : ℕ), Tendsto (fun n => (trials S n : Measure _).real {a | Agree k a l}) along
      (𝓝 ((μ : Measure (Line d)).real {a | Agree k a l}))
  rotation : ∀ g, MeasurePreserving (spin S g) (μ : Measure (Line d)) μ
  shifts : ∀ {R : Node d → S.H} (r : Flip R),
    MeasurePreserving (forward S r) (μ : Measure (Line d)) μ ∧ MeasurePreserving (backward S r) (μ : Measure (Line d)) μ
  stationary : Stationary S μ 1 ∧ Stationary S μ (-1)
  symm : ∀ x y : Node d, cost S.H x y = cost S.H y x
  triangle : ∀ x y z : Node d, cost S.H x z ≤ cost S.H x y + cost S.H y z
  bounds : ∀ x y : Node d, 0 < subdeg S.H x y ∧ cost S.H x y ≤ δ x y * lg d
  positive : ∀ k : ℕ, (k:ℝ) / slope d ≤ ∫ l, meter S k l ∂(μ : Measure (Line d))

theorem law : ∃ μ : ProbabilityMeasure (Line d), Law S μ := by
  obtain ⟨μ,m⟩ := converge S
  exact ⟨μ,m,window_limit S m,spin_invariant S m,fun r =>
    ⟨shift_invariant S m r,reverse_invariant S m r⟩,stationary S m,symmetric S,
    triangle_limit S,bounded_cost S,positive S m⟩
end PathLaw

open PathLaw MeasureTheory

theorem section_eight (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧ InductionAt.{u,v} d ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧ S.Incompatible ∧
        S.FixedFinite ∧ ∃ μ : ProbabilityMeasure (Line d), Law S μ := by
  obtain ⟨d,h,b,k,f,m,c,S,r,n,j,p⟩ := section_seven bad
  exact ⟨d,h,b,k,f,m,c,S,r,n,j,p,law S⟩

end
end PSV
