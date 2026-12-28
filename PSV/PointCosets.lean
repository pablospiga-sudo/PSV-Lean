module

public import PSV.Statements

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]

structure Labelling (X : Type) [Group X] (L : Subgroup (Equiv.Perm (Fin d))) where
  proj : X →* L
  onto : Function.Surjective proj
  x : Fin d
  tr : Transitive L

/-- Only forward stability is required. -/
def Rigid (C : Subgroup X) (σ : C ≃* C) : Prop :=
  ∀ R : Subgroup X, R.Normal → R ≤ C → (∀ a : C, a.val ∈ R → (σ a).val ∈ R) → R = ⊥

namespace Labelling
variable (P : Labelling X L)
abbrev edge := (stabilizer L P.x).comap P.proj
def point (a : X) := P.proj a • P.x
lemma point_one : P.point 1 = P.x := by simp [point]
lemma point_mul (a b : X) : P.point (a*b) = P.proj a • P.point b := by
  rw [point,map_mul,mul_smul];rfl
lemma points : Function.Surjective P.point := by
  intro i
  obtain ⟨g,m,h⟩ := P.tr P.x i
  obtain ⟨a,e⟩ := P.onto ⟨g,m⟩
  exact ⟨a,by rw [point,e];exact h⟩
lemma mem_edge (a : X) : a ∈ P.edge ↔ P.point a = P.x := mem_stabilizer_iff
lemma equal_point (a b : X) : P.point a = P.point b ↔ b⁻¹*a ∈ P.edge := by
  rw [P.mem_edge,P.point_mul,map_inv,inv_smul_eq_iff];rfl

theorem core_eq : P.edge.normalCore = P.proj.ker := by
  ext a
  change (∀ b : X, b*a*b⁻¹ ∈ P.edge) ↔ P.proj a = 1
  constructor
  · intro h
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro i
    obtain ⟨b,rfl⟩ := P.points i
    have e := h b⁻¹
    rw [inv_inv,mul_assoc,← P.equal_point,P.point_mul] at e
    exact e
  intro e b
  rw [P.mem_edge,point,map_mul,map_mul,e,mul_one,map_inv,mul_inv_cancel,one_smul]

def coset (i : Fin d) : X ⧸ P.edge := QuotientGroup.mk (P.points i).choose

lemma coset_point (a : X) : P.coset (P.point a) = ↑a := by
  symm
  exact QuotientGroup.eq.mpr ((P.equal_point _ _).mp (P.points (P.point a)).choose_spec)

lemma coset_bijective : Function.Bijective P.coset := by
  constructor
  · intro i j h
    have e := (P.equal_point _ _).mpr (QuotientGroup.eq.mp h)
    rw [(P.points _).choose_spec,(P.points _).choose_spec] at e
    exact e.symm
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  exact ⟨_,P.coset_point a⟩

lemma coset_action (a : X) (i : Fin d) : a • P.coset i = P.coset (P.proj a • i) := by
  obtain ⟨b,rfl⟩ := P.points i
  rw [← P.point_mul,P.coset_point,P.coset_point];rfl

lemma index_edge : P.edge.index = d :=
  (Nat.card_congr (Equiv.ofBijective P.coset P.coset_bijective).symm).trans (Nat.card_fin d)

end Labelling
end Converse
end
end PSV
