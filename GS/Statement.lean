module
public import GS.Relative
public import GS.Up

/-! The two-type relative bound and the bound on graphs have the same quantifiers
on the degrees and index. In the tree version the group may have any universe.
There is no type-reversing element among the hypotheses. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : Degrees} {x y : V} {A : Subgroup G}

abbrev edge (G : Type v) [Group G] [MulAction G V] (x y : V) :=
  stabilizer G x ⊓ stabilizer G y

def cap (d : Degrees) := max (d false) (d true)
theorem cap_ge (d : Degrees) (i : Bool) : d i ≤ cap d := by
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _

structure Data (Γ : SimpleGraph V) (A : Subgroup G) (m : ℕ) : Prop where
  conn : Γ.Connected
  act : Preserves Γ G
  pair : ∀ x, ∃ k ≤ m, At act A x k
  fin : ∀ x : V, Finite (stabilizer G x)

structure TreeData (d : Degrees) {G : Type v} [Group G] [MulAction G (Node d)]
    (A : Subgroup G) : Prop where
  act : Preserves (tree d) G
  keep : ∀ (g : G) (x : Node d), colour (g • x) = colour x
  pair : ∀ x, At act A x (d (colour x))
  fin : ∀ x : Node d, Finite (stabilizer G x)

theorem TreeData.toData {K : Type v} [Group K] [MulAction K (Node d)] {B : Subgroup K}
    (D : TreeData d B) : Data (tree d) B (cap d) :=
  ⟨(biregular_tree d).connected,D.act,fun x => ⟨_,cap_ge d _,D.pair x⟩,D.fin⟩

def BoundAt (d : Degrees) (h : ℕ) : Prop :=
  ∃ b : ℕ, ∀ (G : Type v) [Group G] [MulAction G (Node d)] [FaithfulSMul G (Node d)]
    (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ h → TreeData d A →
    ∀ x y, (tree d).Adj x y → Nat.card (edge G x y) ≤ b

def TreeBound : Prop := ∀ d : Degrees, (∀ i, 0 < d i) → ∀ h : ℕ, 0 < h → BoundAt.{v} d h

/-- This formulation allows a non-bipartite graph. Local transitivity at the
two given endpoints will imply edge transitivity by connectedness. -/
def GraphAt (d : Degrees) (h : ℕ) : Prop :=
  ∃ b : ℕ, ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
    (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
    ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ h →
    ∀ x y, Γ.Adj x y → At p A x (d false) → At p A y (d true) →
    Nat.card (edge G x y) ≤ b

lemma uppair {K : Type v} [Group K] [MulAction K V] {B : Subgroup K}
    {π : Node d → V} (C : Covers (tree d) Γ π) (p : Preserves Γ K) (z : Node d)
    {k : ℕ} (a : At p B (π z) k) : At (up_act K π) (upstairs B π) z k := by
  obtain ⟨l,h⟩ := a
  have t := local_images C p B z l
  exact ⟨(C.star z).trans l,by rw [t.1,t.2]; exact h⟩

end GS
