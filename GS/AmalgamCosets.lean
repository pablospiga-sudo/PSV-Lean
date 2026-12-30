module
public import GS.RealisePair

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

variable {B : Subgroup X} {C : Subgroup Y}

/-- Inversion turns a right coset labelled by u into the left coset of u⁻¹.
Thus the permutation below acts by right multiplication by g⁻¹. -/
def labels (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a) : X ⧸ B ≃ Fin a :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel B).symm.trans i

def cosetAction (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a) : X →* Equiv.Perm (Fin a) :=
  (labels i).permCongrHom.toMonoidHom.comp (toPermHom X (X ⧸ B))

lemma coset_apply (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a) (g : X) (x : X ⧸ B) :
    cosetAction i g (labels i x) = labels i (g • x) := by
  change labels i (g • (labels i).symm (labels i x)) = _
  rw [Equiv.symm_apply_apply]

lemma right_action (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a) (g u : X) :
    cosetAction i g (i (Quotient.mk _ u)) = i (Quotient.mk _ (u*g⁻¹)) := by
  have t := coset_apply i g (↑(u⁻¹) : X ⧸ B)
  change cosetAction i g (i (Quotient.mk _ (u⁻¹)⁻¹)) =
    i (Quotient.mk _ (g*u⁻¹)⁻¹) at t
  rwa [mul_inv_rev,inv_inv] at t

def cosetLabel (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a)
    (s : Semiprimitive (cosetAction i).range) : Labelling X (cosetAction i).range :=
  ⟨(cosetAction i).rangeRestrict,(cosetAction i).rangeRestrict_surjective,labels i ↑(1:X),s.1⟩

lemma coset_edge (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a)
    (s : Semiprimitive (cosetAction i).range) : (cosetLabel i s).edge = B := by
  ext g
  rw [Labelling.mem_edge]
  change cosetAction i g (labels i ↑(1:X)) = labels i ↑(1:X) ↔ _
  rw [coset_apply,Equiv.apply_eq_iff_eq,← mem_stabilizer_iff,stabilizer_quotient]

def NoCommon (φ : B ≃* C) : Prop :=
  ∀ (R : Subgroup X) (T : Subgroup Y), R.Normal → T.Normal → R ≤ B → T ≤ C →
    (∀ z : B, z.val ∈ R ↔ (φ z).val ∈ T) → R = ⊥

/-- Corollary 1.6 for actual subgroups with an explicit identification.
The two equivalences specify their indices and label the right cosets. -/
theorem faithful_amalgams (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℕ, 0 < c ∧ ∀ {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
      {B : Subgroup X} {C : Subgroup Y} (φ : B ≃* C), NoCommon φ →
      ∀ (i : Quotient (QuotientGroup.rightRel B) ≃ Fin a)
        (j : Quotient (QuotientGroup.rightRel C) ≃ Fin b),
      Semiprimitive (cosetAction i).range → Semiprimitive (cosetAction j).range →
      Nat.card B ≤ c := by
  obtain ⟨c,h,k⟩ := amalgams a b ha hb
  refine ⟨c,h,?_⟩
  intro X Y _ _ _ _ B C φ t i j s r
  let e := MulEquiv.subgroupCongr (coset_edge i s)
  let f := MulEquiv.subgroupCongr (coset_edge j r)
  rw [← Nat.card_congr e.toEquiv]
  apply k s r (cosetLabel i s) (cosetLabel j r) (e.trans (φ.trans f.symm))
  intro R T n m l p u
  rw [coset_edge] at l p
  apply t R T n m l p
  intro z
  have v := u (e.symm z)
  rw [MulEquiv.trans_apply,e.apply_symm_apply] at v
  exact v

end Amalgam
end
end GS
