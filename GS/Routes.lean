module
public import GS.MapsAtEdge

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

section
variable {V : Type u} {Γ : SimpleGraph V} {x y z w : V}
theorem unique_predecessor (t : Γ.IsTree) (a : Γ.Adj x z) (b : Γ.Adj y z)
    (hx : Γ.dist w x < Γ.dist w z) (hy : Γ.dist w y < Γ.dist w z) : x = y := by
  obtain ⟨p,hp,e⟩ := (t.connected w z).exists_path_of_dist
  have f {u : V} (k : Γ.Adj u z) (r : Γ.dist w u < Γ.dist w z) : p.penultimate = u := by
    obtain ⟨q,hq,l⟩ := (t.connected w u).exists_path_of_dist
    by_cases h : u ∈ p.support
    · rw [t.isAcyclic.path_concat hq hp k h,Walk.penultimate_concat]
    have v := t.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp k h
    rw [t.isAcyclic.path_concat hp hq k.symm v,Walk.length_concat] at l
    omega
  exact (f a hx).symm.trans (f b hy)
end
variable {d : Degrees} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X Y : Subgroup G} {x y z : Node d} {g b : G}

structure Joined (X Y : Subgroup G) (x y : Node d) : Prop where
  act : Preserves (tree d) G
  edge : (tree d).Adj x y
  fix : X ≤ stabilizer G x
  other : Y ≤ stabilizer G y
  across : ∀ b ∈ X, b • y = y → b ∈ Y
  back : ∀ b ∈ Y, b • x = x → b ∈ X

/-- After a turn the moving endpoint increases its distance from the initial
vertex. A return across the same edge is absorbed into the preceding letter. -/
inductive Route (X Y : Subgroup G) (x y : Node d) : G → Prop
  | start {g : G} (m : g ∈ X) : Route X Y x y g
  | left {g b : G} (r : Route X Y x y g) (m : b ∈ X)
      (u : (tree d).dist x (g • x) < (tree d).dist x ((g*b) • y)) : Route X Y x y (g*b)
  | right {g b : G} (r : Route X Y x y g) (m : b ∈ Y)
      (u : (tree d).dist x (g • y) < (tree d).dist x ((g*b) • x)) : Route X Y x y (g*b)

namespace Joined
variable (F : Joined X Y x y)
include F

lemma symm : Joined Y X y x := ⟨F.act,F.edge.symm,F.other,F.fix,F.back,F.across⟩

lemma cancel_right (g : G) (m : b ∈ Y)
    (k : (tree d).dist x (g • x) < (tree d).dist x (g • y))
    (l : ¬ (tree d).dist x (g • y) < (tree d).dist x ((g*b) • x)) : b ∈ X := by
  have j := (F.act (g*b) _ _).mp F.edge
  rw [mul_smul g b y,mem_stabilizer_iff.mp (F.other m)] at j
  have u := (biregular_tree d).dist_ne_of_adj x j
  have h := unique_predecessor (biregular_tree d) j ((F.act g _ _).mp F.edge) (by omega) k
  rw [mul_smul] at h
  exact F.back _ m (MulAction.injective g h)

lemma cancel_left (g : G) (m : b ∈ X)
    (k : (tree d).dist x (g • y) < (tree d).dist x (g • x))
    (l : ¬ (tree d).dist x (g • x) < (tree d).dist x ((g*b) • y)) : b ∈ Y := by
  have j := (F.act (g*b) _ _).mp F.edge.symm
  rw [mul_smul g b x,mem_stabilizer_iff.mp (F.fix m)] at j
  have u := (biregular_tree d).dist_ne_of_adj x j
  have h := unique_predecessor (biregular_tree d) j ((F.act g _ _).mp F.edge.symm) (by omega) k
  rw [mul_smul] at h
  exact F.across _ m (MulAction.injective g h)

lemma post (r : Route X Y x y g) : ∀ b : G, b ∈ X ∨ b ∈ Y → Route X Y x y (g*b) := by
  induction r with
  | @start a h =>
    rintro b (m|m)
    · exact .start (mul_mem h m)
    by_cases w : (tree d).dist x (a • y) < (tree d).dist x ((a*b) • x)
    · exact .right (.start h) m w
    have e := (F.act a _ _).mp F.edge
    rw [mem_stabilizer_iff.mp (F.fix h)] at e
    exact .start (mul_mem h (F.cancel_right a m
      (by rw [mem_stabilizer_iff.mp (F.fix h),dist_self,dist_eq_one_iff_adj.mpr e];decide) w))
  | @left a u r h v ih =>
    rintro b (m|m)
    · rw [mul_assoc];exact ih _ (.inl (mul_mem h m))
    by_cases w : (tree d).dist x ((a*u) • y) < (tree d).dist x ((a*u*b) • x)
    · exact .right (.left r h v) m w
    have j := F.cancel_right (a*u) m (by rw [mul_smul a u x,mem_stabilizer_iff.mp (F.fix h)];exact v) w
    rw [mul_assoc]; exact ih _ (.inl (mul_mem h j))
  | @right a u r h v ih =>
    rintro b (m|m)
    · by_cases w : (tree d).dist x ((a*u) • x) < (tree d).dist x ((a*u*b) • y)
      · exact .left (.right r h v) m w
      have j := F.cancel_left (a*u) m (by rw [mul_smul a u y,mem_stabilizer_iff.mp (F.other h)];exact v) w
      rw [mul_assoc]; exact ih _ (.inr (mul_mem h j))
    rw [mul_assoc];exact ih _ (.inr (mul_mem h m))

lemma route (m : g ∈ X ⊔ Y) : Route X Y x y g := by
  rw [sup_eq_closure] at m
  induction m using Subgroup.closure_induction_right with
  | one => exact .start (one_mem _)
  | mul_right _ _ b h t => exact F.post t b h
  | mul_inv_cancel _ _ b h t => exact F.post t b⁻¹ (Or.imp X.inv_mem Y.inv_mem h)

lemma vertex (m : g ∈ X ⊔ Y) (f : g • x = x) : g ∈ X := by
  have r := F.route m
  clear m
  induction r with
  | start h => exact h
  | left _ h _ ih =>
    rw [mul_smul,mem_stabilizer_iff.mp (F.fix h)] at f
    exact mul_mem (ih f) h
  | right _ _ p _ => rw [f,dist_self] at p;omega
end Joined
end
end GS
