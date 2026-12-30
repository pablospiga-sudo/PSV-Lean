module
public import GS.Statement
public import PSV.Base

/-! Orbit sizes at the two ends of an edge. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {x y : V} {A : Subgroup G} {p : Preserves Γ G} {k : ℕ}

theorem At.orbit_eq (r : At p A x k) (e : Γ.Adj x y) :
    orbit (stabilizer G x) y = Γ.neighborSet x := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    have t := (p g.val _ _).mp e
    rw [mem_stabilizer_iff.mp g.property] at t
    exact t
  intro h
  obtain ⟨g,_,u,w⟩ := r.star _ _ e h
  exact ⟨⟨g,mem_stabilizer_iff.mpr u⟩,w⟩

theorem At.subdegree (r : At p A x k) (e : Γ.Adj x y) : subdeg G x y = k := by
  have t := r.orbit_eq e
  obtain ⟨l,_⟩ := r
  change (stabilizer (stabilizer G x) y).index = k
  rw [index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer (stabilizer G x) y),
      t,Nat.card_congr l,Nat.card_fin]

theorem At.order (r : At p A x k) (e : Γ.Adj x y) :
    Nat.card (stabilizer G x) = k * Nat.card (edge G x y) := by
  have t := r.subdegree e
  change (stabilizer G y).relIndex (stabilizer G x) = k at t
  rw [← relIndex_mul_card (stabilizer G y) (stabilizer G x),t,inf_comm]

theorem setwise (G : Type v) [Group G] [MulAction G V] (n : x ≠ y) :
    Nat.card (stabilizer G ({x,y} : Set V)) ≤ 2 * Nat.card (edge G x y) := by
  let K := stabilizer G ({x,y} : Set V)
  have both {g : G} (m : g ∈ K) : ({g • x,g • y} : Set V) = {x,y} := by
    simpa only [Set.smul_set_insert,Set.smul_set_singleton] using mem_stabilizer_iff.mp m
  have eq : stabilizer G x ⊓ K = edge G x y := by
    ext g
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,mem_stabilizer_iff.mpr ?_⟩
      have t := both b
      rw [mem_stabilizer_iff.mp a] at t
      have u : y ∈ ({x,g • y} : Set V) := t.symm ▸ (by simp : y ∈ ({x,y} : Set V))
      exact ((Set.mem_insert_iff.mp u).resolve_left (Ne.symm n) : y = g • y).symm
    rintro ⟨a,b⟩
    refine ⟨a,mem_stabilizer_iff.mpr ?_⟩
    rw [Set.smul_set_insert,Set.smul_set_singleton,mem_stabilizer_iff.mp a,
      mem_stabilizer_iff.mp b]
  have small : (stabilizer G x).relIndex K ≤ 2 := by
    change (stabilizer K x).index ≤ 2
    rw [index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer K x)]
    have sub : orbit K x ⊆ ({x,y} : Set V) := by
      rintro _ ⟨g,rfl⟩
      change g.val • x ∈ ({x,y} : Set V)
      rw [← both g.property]
      exact Set.mem_insert _ _
    rw [Nat.card_coe_set_eq,← Set.ncard_pair n]
    exact Set.ncard_le_ncard sub (by simp)
  change Nat.card K ≤ _
  rw [← relIndex_mul_card (stabilizer G x) K,eq]
  exact Nat.mul_le_mul_right _ small

end GS
