module
public import GS.AmalgamCosets
public import GS.PairNecessity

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

theorem reverse {n : ℕ} (w : Witness L M n) : Witness M L n := by
  obtain ⟨V,G,k,l,g,m,f,Γ,conn,p,x,y,e,i,j,r,u,h⟩ := w
  exact ⟨V,G,k,l,g,m,f,Γ,conn,p,y,x,e.symm,j,i,u,r,by
    rw [show GS.edge G y x = GS.edge G x y from inf_comm _ _];exact h⟩

theorem necessary (hb : 2 ≤ b) (t : Transitive L) (u : Transitive M)
    (r : Restrictive L M) : Semiprimitive L := by
  by_contra f
  obtain ⟨A⟩ := obstruction t f
  obtain ⟨c,k⟩ := r
  obtain ⟨n,h,w⟩ := Rows.unbounded A u hb c
  exact h.not_ge (k n w)

/-- Corollary 1.5. Both directions, including finite witnesses to necessity. -/
theorem pairs (ha : 2 ≤ a) (hb : 2 ≤ b) (t : Transitive L) (u : Transitive M) :
    Restrictive L M ↔ Semiprimitive L ∧ Semiprimitive M := by
  constructor
  · intro r
    refine ⟨necessary hb t u r,necessary ha u t ?_⟩
    obtain ⟨c,k⟩ := r
    exact ⟨c,fun n w => k n (reverse w)⟩
  exact fun h => sufficient (by omega) (by omega) h.1 h.2

end Amalgam
end
end GS
