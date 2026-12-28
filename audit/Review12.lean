import PSV

/-! Downstream checks of the statement and of the concrete construction. -/
open PSV MulAction SimpleGraph
namespace Review12
universe u v
variable {d : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}

/-- Expand both sides of the equivalence. In particular a single c precedes
the quantifiers over the graph and acting group. -/
theorem expanded (hd : 0 < d) (t : ∀ i j : Fin d, ∃ g ∈ L, g i = j) :
    (∃ c : ℕ, ∀ (V : Type u) (G : Type v) [Finite V] [Group G] [MulAction G V]
        [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → ∀ p : Preserves Γ G,
      (∀ x, ∃ e : Γ.neighborSet x ≃ Fin d, (starHom p x e).range = L) →
      ∀ x y, Γ.Adj x y → Nat.card ↥(stabilizer G x ⊓ stabilizer G y : Subgroup G) ≤ c) ↔
    ∀ J ≤ L, (∀ a ∈ L, ∀ g ∈ J, a*g*a⁻¹ ∈ J) →
      (∀ i j : Fin d, ∃ g ∈ J, g i = j) ∨ (∀ g ∈ J, ∀ i : Fin d, g i = i → g = 1) := by
  exact (conjecture.{u,v} d hd L t).trans ⟨fun h => h.2,fun h => ⟨t,h⟩⟩

/-- Eliminate the witness wrapper. The group is finite and acts faithfully.
The same L is obtained in every star at once. -/
theorem large_arc (t : Transitive L) (s : ¬ Semiprimitive L) (c : ℕ) :
    ∃ (V : Type u) (G : Type v) (_ : Finite V) (_ : Finite G) (_ : Group G)
      (_ : MulAction G V) (_ : FaithfulSMul G V) (_ : IsPretransitive G V)
      (Γ : SimpleGraph V) (_ : Γ.Connected) (p : Preserves Γ G),
      (∀ x, ∃ e : Γ.neighborSet x ≃ Fin d, (starHom p x e).range = L) ∧
      (∀ x y z w, Γ.Adj x y → Γ.Adj z w → ∃ g : G, g • x = z ∧ g • y = w) ∧
      ∃ x y, Γ.Adj x y ∧ c < Nat.card ↥(stabilizer G x ⊓ stabilizer G y : Subgroup G) := by
  obtain ⟨n,h,V,G,f,g,k,a,r,u,Γ,t,p,l,b,x,y,m,e⟩ := section_twelve.{u,v} t s c
  exact ⟨V,G,f,g,k,a,r,u,Γ,t,p,l,b,x,y,m,e.symm ▸ h⟩

theorem example_four (A : Converse.Failure L) {D : A.B} (h : D ≠ A.base) :
    (List.range 5).map (fun r => A.flip 4 r A.base) = [1,0,3,2,4] ∧
    [1,2,3,4].map (fun r => A.flip 4 r D) = [2,1,4,3] := by
  simp only [Converse.Failure.flip,ite_eq_right h]
  exact ⟨rfl,rfl⟩

end Review12
#print axioms Review12.expanded
#print axioms Review12.large_arc
#print axioms Review12.example_four
