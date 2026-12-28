import PSV

/-!
Interface audit for Section 4. The statements below use an intersection of
ideals, explicit finite triples, and elementwise conditions on the group row.
They are downstream tests and do not enter the main library.
-/
open PSV Module
open scoped Pointwise
noncomputable section
namespace Review
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

def ideals (A : Subalgebra K (End K V)) : Set (Submodule K (End K V)) :=
  {J | J ≤ A.toSubmodule ∧
    (∀ a ∈ A, ∀ b ∈ A, a*b-b*a ∈ J) ∧
    (∀ a ∈ A, ∀ b ∈ J, a*b ∈ J) ∧
    (∀ a ∈ J, ∀ b ∈ A, a*b ∈ J)}

def ideal (A : Subalgebra K (End K V)) := sInf (ideals A)

theorem coincidence (A : Subalgebra K (End K V)) : ideal A = Operators.D A := by
  apply le_antisymm
  · exact sInf_le (show Operators.D A ∈ ideals A from
      ⟨fun _ h => Operators.D_mem h,
        fun _ h _ k => Operators.D_comm h k,
        fun _ h _ k => Operators.D_left h k,
        fun _ h _ k => Operators.D_right h k⟩)
  · exact le_sInf fun _ h => Operators.D_min h.2.1 h.2.2.1 h.2.2.2

-- Every three-element set is counted at most once regardless of how its
-- indices are enumerated. Multiplication of submodules means span of products.
open Classical in
theorem triples [Module.Finite K V] {n : ℕ} (A : Fin n → Subalgebra K (End K V))
    (cross : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a*b = b*a) :
    (Finset.univ.filter fun s : Finset (Fin n) =>
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ s = {i,j,k} ∧
        ideal (A i) * ideal (A j) * ideal (A k) ≠ ⊥).card ≤ (finrank K V)^2 ∧
    ((∀ i j k, i ≠ j → i ≠ k → j ≠ k → ideal (A i) * ideal (A j) * ideal (A k) = ⊥) →
      ∀ a b c : Fin n → End K V, (∀ i, a i ∈ ideal (A i)) →
      (∀ i, b i ∈ ideal (A i)) → (∀ i, c i ∈ ideal (A i)) →
      ∑ i, finrank K (LinearMap.range (a i * b i * c i)) ≤ 2 * finrank K V) := by
  have p : Operators.Cross A := fun _ _ h _ ha _ hb => cross _ _ h _ ha _ hb
  constructor
  · refine le_trans (Finset.card_le_card ?_) (Operators.triple_count p)
    intro s hs
    obtain ⟨i,j,k,h,l,r,e,m⟩ := (Finset.mem_filter.mp hs).2
    exact (Operators.bad_iff _).mpr ⟨i,j,k,h,l,r,e,by simpa only [coincidence] using m⟩
  · intro h a b c ha hb hc
    simp only [coincidence] at h ha hb hc
    exact Operators.triple_rank (B := A) (fun _ _ _ => h _ _ _) ha hb hc

-- Neither topology on the subgroup nor a linear action of g is assumed.
theorem row {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c) (x : Node d) (g : S.H)
    (A : ℕ → Subgroup S.H)
    (conj : ∀ i, ∀ a : S.H, a ∈ A i ↔ ∃ b ∈ A 0, g^i * b * (g^i)⁻¹ = a)
    (inside : ∀ i, ∀ a ∈ A i, a.val ∈ S.H₀ ∧
      ∀ y, (tree d).dist x y ≤ 1 → a.val y = y)
    (cross : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a*b = b*a) :
    Group.IsSolvable (A 0) := by
  have eq (i : ℕ) : A i = cj (g^i) (A 0) := Subgroup.ext (conj i)
  apply S.no_row x (A 0) g
  · intro i
    rw [← eq i]
    exact fun _ ha => inside i _ ha
  · intro i j h
    rw [← eq i, ← eq j]
    exact fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb => (cross i j h a ha b hb).symm

#print axioms Review.triples
#print axioms Review.row
end Review
end
