module

public import PSV.TreeRank

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series
open Topology TopologicalSpace

/-- A single base suffices to recognise membership, on either list. -/
theorem one_root (B : S.Parts) (a : S.Pair)
    (h : ∀ t, ∃ b ∈ S.joint B, (∀ y ∈ disk (root d) t, b.1 y = a.1 y) ∧
       ∀ z : S.D, z.val ∈ S.F (root d) t → b.2 z = a.2 z) : a ∈ S.joint B := by
  let covered : S.Test → ℕ → Prop
    | .inl (x,_) => fun i => x ∈ disk (root d) i
    | .inr (z,_) => fun i => z.val ∈ S.F (root d) i
  have monot : ∀ a i j, i ≤ j → covered a i → covered a j := by
    rintro (⟨x,y⟩|⟨z,w⟩) i j k m
    · exact le_trans (show (tree d).dist (root d) x ≤ i from m) k
    exact S.fm _ k m
  have all (k : S.Test) : ∃ t, covered k t := by
    rcases k with ⟨x,y⟩|⟨z,w⟩
    · exact ⟨(tree d).dist (root d) x,Nat.le_refl _⟩
    exact (S.at_F _).mp z.property
  apply S.recognize B
  intro t r
  obtain ⟨j,l⟩ := fit covered monot _ t.finite_toSet (fun k _ => all k)
  obtain ⟨b,m,u,v⟩ := h j
  refine ⟨b,m,?_⟩
  rintro (⟨x,y⟩|⟨z,w⟩) k
  · exact (u x (l _ k)).trans (r _ k)
  exact (v z (l _ k)).trans (r _ k)

theorem ker_A {a : S.Pair} (m : a ∈ S.AA) (k : a.1 = 1)
    (z : S.D) (u : z.val ∈ S.space) : a.2 z = z :=
  S.same_W _ u m (S.AA.one_mem) k

/-- The order bound on a named level is uniform in the centre. -/
theorem retained_size (x : Node d) (t : ℕ) :
    Nat.card (S.F x t) ≤ 2^(constant d h * (t+1)) := by
  rw [pow_mul]
  exact (S.front_bound x t).2.trans (Nat.pow_le_pow_left
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) _)

/-- The data supplied to later sections. The two sorts have different kernels. -/
structure Conclusions : Prop where
  treeGroup : Preserves (tree d) S.H
  transitive : IsPretransitive S.H (Node d)
  faithful : FaithfulSMul S.H (Node d)
  marked : (starHom treeGroup (root d) S.label).range = c.1 ∧
    ((S.H₀.subgroupOf S.H).subgroupOf (stabilizer S.H (root d))).map
      (starHom treeGroup (root d) S.label) = c.2.1
  closedJoint : IsClosed (S.HH : Set S.Pair)
  closedImage : IsClosed (S.H : Set (Equiv.Perm (Node d)))
  projection : Continuous S.rho ∧ IsOpenMap S.rho ∧ Function.Surjective S.rho ∧
    IsCompact (S.rho.ker : Set S.HH)
  nondiscrete : ¬ DiscreteTopology S.H
  compactOpen : ∀ x : Node d,
    IsCompact {a : S.HH | a.val.1 x = x} ∧ IsOpen {a : S.HH | a.val.1 x = x} ∧
    IsCompact {a : S.H | a.val x = x} ∧ IsOpen {a : S.H | a.val x = x}
  distinguished : Inside S.HH S.AA ∧ 0 < S.AA.relIndex S.HH ∧ S.AA.relIndex S.HH ≤ h
  distinguishedImage : Inside S.H S.H₀ ∧ 0 < S.H₀.relIndex S.H ∧ S.H₀.relIndex S.H ≤ h
  vectorSpace : Elementary c.2.2.val S.space
  dimensions : ∀ x t, t+1 ≤ (S.elementary x t).dim ∧
    (S.elementary x t).dim ≤ Nat.clog 2 (rateBase d h) * (t+1)
  growth : ∀ x : Node d, ∀ a : S.H₀, ∀ u : a.val x = x, ∀ s : ℕ, 1 ≤ s →
    (∀ y ∈ disk x s, a.val y = y) → (∃ z ∈ disk x (s+1), a.val z ≠ z) →
    ∀ t ≥ s, t-s ≤ S.rankAt u t * (2*(d-1))
  smallOrbits : ∀ x z m, 1 ≤ m → (S.orb x z).ncard ≤ m →
    z.val ∈ S.F x (constant d h * (1 + Nat.log 2 m))
  fixedElements : ∀ x y, (tree d).Adj x y → ∀ z : S.D,
    S.Active x (S.fixed z) → S.Active y (S.fixed z) → z = 1

theorem conclusions : S.Conclusions :=
  ⟨S.H_act,S.H_trans,S.H_faith,S.local_pair,S.closed _,S.view_closed _,
    ⟨S.rho_cont,S.rho_open,S.rho_surj,S.kernel_compact⟩,S.nondiscrete,S.compact_open_vertex,
    ⟨S.normal,S.joint_index⟩,⟨S.view_normal,S.view_index⟩,S.vector,S.dimensions,
    fun _ a u s p f m _ t => S.deep_movement a u s p f m t,fun x z _ => S.small_orbits x z,
    fun _ _ e z => S.common_fixed e z⟩

end Series

/-- Conditional reduction from failure of the relative theorem, with the original universe
parameters for the smaller-valency induction hypothesis. -/
theorem section_three (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧
      (∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k) ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions := by
  obtain ⟨d,h,b,k,f,m,c,⟨S⟩⟩ := common_tree bad
  exact ⟨d,h,b,k,f,m,c,S,S.conclusions⟩

end
end PSV
