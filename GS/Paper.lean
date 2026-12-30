module
public import GS.Pairs

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Converse
namespace Amalgam
variable {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))}
variable {X Y G : Type} [Group X] [Group Y] [Group G]
variable (P : Labelling X L) (Q : Labelling Y M) (σ : P.edge ≃* Q.edge)

variable {V : Type} [MulAction G V] {Γ : SimpleGraph V} {p : Preserves Γ G}

def HasLocal (p : Preserves Γ G) (x : V) (L : Subgroup (Equiv.Perm (Fin a))) :=
  ∃ i : Γ.neighborSet x ≃ Fin a, (starHom p x i).range = L

def HasPair (p : Preserves Γ G) (L : Subgroup (Equiv.Perm (Fin a)))
    (M : Subgroup (Equiv.Perm (Fin b))) :=
  ∀ x y, Γ.Adj x y → (HasLocal p x L ∧ HasLocal p y M) ∨ (HasLocal p y L ∧ HasLocal p x M)

def LocallyRestrictive (L : Subgroup (Equiv.Perm (Fin a))) (M : Subgroup (Equiv.Perm (Fin b))) :=
  ∃ c : ℕ, ∀ (V G : Type) [Finite V] [Group G] [MulAction G V] [FaithfulSMul G V]
    (Γ : SimpleGraph V), Γ.Connected → ∀ p : Preserves Γ G, HasPair p L M →
    ∀ x y, Γ.Adj x y → Nat.card (GS.edge G x y) ≤ c

lemma HasLocal.move {x : V} (u : HasLocal p x L) (g : G) : HasLocal p (g • x) L := by
  obtain ⟨i,rfl⟩ := u
  have t := PSV.Paper.image_eq p i g ⊤ inferInstance
  simp only [top_subgroupOf,Subgroup.map_top] at t
  exact ⟨_,t⟩

lemma HasLocal.at_bot {x : V} (u : HasLocal p x L) (t : Transitive L) : At p ⊥ x a := by
  obtain ⟨i,e⟩ := u
  refine ⟨i,?_⟩
  rw [bot_subgroupOf,Subgroup.map_bot,weak_bot,e]
  exact t

lemma all_edges [Finite G] (c : Γ.Connected) {x y : V} (e : Γ.Adj x y)
    (s : Transitive L) (t : Transitive M) (l : HasLocal p x L) (r : HasLocal p y M) :
    HasPair p L M := by
  have i := l.at_bot s
  have j := r.at_bot t
  have d : Data Γ (⊥ : Subgroup G) (max a b) := by
    refine ⟨c,p,?_,fun _ => inferInstance⟩
    intro z
    let F (v : V) := (∃ g : G, g • x = v) ∨ ∃ g : G, g • y = v
    have H : F z := by
      refine spread c (x:=x) (P:=F) (.inl ⟨1,one_smul _ _⟩) ?_ z
      intro v w h m
      exact m.elim (fun f => .inr (step_orbit i e f h)) (fun f => .inl (step_orbit j e.symm f h))
    rcases H with ⟨g,rfl⟩|⟨g,rfl⟩
    · exact ⟨a,le_max_left _ _,i.transport g⟩
    exact ⟨b,le_max_right _ _,j.transport g⟩
  intro u v f
  obtain ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := d.edge_move e f
  · exact .inl ⟨l.move g,r.move g⟩
  exact .inr ⟨l.move g,r.move g⟩

theorem pair_conventions (s : Transitive L) (t : Transitive M) :
    LocallyRestrictive L M ↔ Restrictive L M := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,?_⟩
    rintro n ⟨V,G,_,_,_,_,_,Γ,r,p,x,y,e,i,j,f,g,k⟩
    rw [← k]
    exact h V G Γ r p (all_edges r e s t ⟨i,f⟩ ⟨j,g⟩) x y e
  rintro ⟨c,h⟩
  refine ⟨c,?_⟩
  intro V G _ _ _ _ Γ r p m x y e
  let _ : Finite G := Finite.of_injective (toPermHom G V)
    (toPerm_injective (α:=G) (β:=V))
  apply h
  rcases m x y e with ⟨⟨i,l⟩,⟨j,k⟩⟩|⟨⟨i,l⟩,⟨j,k⟩⟩
  · exact ⟨V,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      Γ,r,p,x,y,e,i,j,l,k,rfl⟩
  exact ⟨V,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Γ,r,p,y,x,e.symm,i,j,l,k,by unfold GS.edge;rw [inf_comm]⟩

/-- Corollary 1.5 in the unordered convention, without assuming G finite. -/
theorem locally_restrictive_iff (ha : 2 ≤ a) (hb : 2 ≤ b) (s : Transitive L) (t : Transitive M) :
    LocallyRestrictive L M ↔ Semiprimitive L ∧ Semiprimitive M :=
  (pair_conventions s t).trans (pairs ha hb s t)

end Amalgam

/-- Theorem 1.7 with a positive bound chosen before the graph and its group.
The graph may be any connected simple graph. Local groups are required only
at the endpoints in question. No transitivity is imposed on the A-images. -/
theorem two_type (a b h : ℕ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    ∃ c : ℕ, 0 < c ∧
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
      (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
      ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ h →
      ∀ x y, Γ.Adj x y →
      ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
      Weak (starHom p x i).range ((A.subgroupOf (stabilizer G x)).map (starHom p x i)) →
      Weak (starHom p y j).range ((A.subgroupOf (stabilizer G y)).map (starHom p y j)) →
      Nat.card (edge G x y) ≤ c := by
  have pos : ∀ t, 0 < degrees a b t := by
    rintro (_|_)
    · exact ha
    exact hb
  obtain ⟨c,k⟩ := relative_bound.{u,v} (degrees a b) pos h hh
  refine ⟨c+1,Nat.succ_pos _,?_⟩
  intro V G _ _ _ Γ conn f p A n k' l x y e i j r s
  exact Nat.le_succ_of_le (k V G Γ conn f p A n k' l x y e ⟨i,r⟩ ⟨j,s⟩)
end
end GS
