module
public import GS.SectionEleven

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Paper

/-- Apply the two-type theorem with both types of the same degree. -/
theorem vertex_bound : RelativeBound.{u,v} := by
  intro d h hd hh
  obtain ⟨b,t⟩ := relative_bound.{u,v} (fun _ => d) (fun _ => hd) h hh
  refine ⟨d*b,?_⟩
  intro V G _ _ _ _ Γ conn f p A n k l r x
  have a (v : V) : At p A v d := by
    obtain ⟨e,z⟩ := r v
    exact ⟨e,weak_of_relative z⟩
  obtain ⟨e,_⟩ := r x
  let y := e.symm ⟨0,hd⟩
  have g : Γ.Adj x y.val := y.property
  rw [(a x).order g]
  exact Nat.mul_le_mul_left _ (t V G Γ conn f p A n k l x _ g (a x) (a _))

/-- PSV, using the two-type theorem and the finite converse. -/
theorem psv : Conjecture.{u,v} := conjecture_of_inputs vertex_bound PSV.necessity

/-- Theorem 1.3. The relative condition is imposed at the chosen vertex only.
The positive bound is chosen before the graph and its group. -/
theorem vertex_relative (d h : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ b : ℕ, 0 < b ∧
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → (∀ y : V, Finite (stabilizer G y)) →
      ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ h →
      ∀ (x : V) (e : Γ.neighborSet x ≃ Fin d),
      Relative (starHom p x e).range ((A.subgroupOf (stabilizer G x)).map (starHom p x e)) →
      Nat.card (stabilizer G x) ≤ b := by
  obtain ⟨b,t⟩ := vertex_bound.{u,v} d h hd hh
  refine ⟨b+1,Nat.succ_pos _,?_⟩
  intro W K _ _ _ _ Δ c f p A n k l x e r
  exact Nat.le_succ_of_le (t W K Δ c f p A n k l (all_stars p e A n r) x)

/-- Corollary 1.2. The same function works for the quasiprimitive
and primitive cases, including infinite graphs with finite stabilisers. -/
theorem weiss_praeger :
    ∃ f : ℕ → ℕ, ∀ d : ℕ, 0 < d →
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → ∀ (p : Preserves Γ G) (x : V), Finite (stabilizer G x) →
      ∀ e : Γ.neighborSet x ≃ Fin d,
      (IsQuasiPreprimitive (starHom p x e).range (Fin d) ∨
       IsPreprimitive (starHom p x e).range (Fin d)) →
      Nat.card (stabilizer G x) ≤ f d := by
  let f : ℕ → ℕ := fun d => if hd : 0 < d then
    (vertex_relative.{u,v} d 1 hd Nat.one_pos).choose else 0
  refine ⟨f,?_⟩
  intro k hk W K _ _ _ _ Δ c p y m e cond
  have semi : Semiprimitive (starHom p y e).range := by
    rcases cond with q | q
    · exact quasi_semi q
    exact quasi_semi inferInstance
  simp only [f,dite_eq_left hk]
  apply (vertex_relative.{u,v} k 1 hk Nat.one_pos).choose_spec.2 W K Δ c
    (finite_stars m) p ⊤ inferInstance inferInstance (by rw [Subgroup.index_top]) y e
  rwa [Subgroup.top_subgroupOf,Subgroup.map_top,relative_self]

end
end GS
