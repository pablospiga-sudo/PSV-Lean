module

public import PSV.Local
public import Mathlib.Data.Fintype.Perm

/-!
# Short lists of conjugates, Section 2.2

Instead of counting all orbits, grow just the orbit of a fixed point.
Among the subfamilies S with |S| < |orbit(x)| choose one maximizing the
orbit. Adding a generator cannot enlarge this orbit, so all generators
and their inverses preserve it.
-/
@[expose] public section

namespace PSV
open Subgroup
universe u
variable {Ω : Type u}

private def reached (x : Ω) (S : Finset (Equiv.Perm Ω)) : Set Ω :=
  {z | ∃ b ∈ closure (S : Set (Equiv.Perm Ω)), b x = z}

private theorem stable (x : Ω) (S : Finset (Equiv.Perm Ω))
    {g : Equiv.Perm Ω} (hg : g ∈ closure (S : Set (Equiv.Perm Ω))) (z : Ω) :
    z ∈ reached x S ↔ g z ∈ reached x S := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨g * b, mul_mem hg hb, rfl⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨g⁻¹ * b, mul_mem (inv_mem hg) hb, ?_⟩
    rw [Equiv.Perm.mul_apply, h, Equiv.Perm.coe_inv, g.symm_apply_apply]

theorem short_transitive_list [Fintype Ω] (x : Ω) (T : Set (Equiv.Perm Ω))
    (t : Transitive (closure T)) :
    ∃ S : Finset (Equiv.Perm Ω), (S : Set (Equiv.Perm Ω)) ⊆ T ∧
      S.card ≤ Fintype.card Ω - 1 ∧ Transitive (closure (S : Set (Equiv.Perm Ω))) := by
  classical
  let size (S : Finset (Equiv.Perm Ω)) := (reached x S).toFinset.card
  let candidates := Finset.univ.filter (fun S : Finset (Equiv.Perm Ω) =>
    (S : Set (Equiv.Perm Ω)) ⊆ T ∧ S.card < size S)
  have base (S : Finset (Equiv.Perm Ω)) : x ∈ reached x S :=
    ⟨1, one_mem _, rfl⟩
  have start : (∅ : Finset (Equiv.Perm Ω)) ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
    exact Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr (base _)⟩
  obtain ⟨S, hS, best⟩ := Finset.exists_max_image candidates size ⟨_, start⟩
  obtain ⟨sub, low⟩ := (Finset.mem_filter.mp hS).2
  have high : size S ≤ Fintype.card Ω := Finset.card_le_univ _
  refine ⟨S, sub, by omega, ?_⟩
  have noGrowth (g : Equiv.Perm Ω) (hg : g ∈ T) :
      reached x S = reached x (insert g S) := by
    have incl : reached x S ⊆ reached x (insert g S) := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨b, closure_mono (show (S : Set (Equiv.Perm Ω)) ⊆
        (↑(insert g S : Finset (Equiv.Perm Ω)) : Set (Equiv.Perm Ω)) from
        fun _ h => Finset.mem_insert_of_mem h) hb, rfl⟩
    apply Set.Subset.antisymm incl
    by_contra notSub
    have increase : size S < size (insert g S) :=
      Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr ⟨incl, notSub⟩)
    have good : insert g S ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | old
        · exact hg
        · exact sub old
      · have := Finset.card_insert_le g S
        omega
    exact (Nat.not_le.mpr increase) (best _ good)
  have invariant (g : Equiv.Perm Ω) (hg : g ∈ closure T) :
      ∀ z, z ∈ reached x S ↔ g z ∈ reached x S := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      intro z
      rw [noGrowth g h]
      exact stable _ _ (subset_closure (Finset.mem_insert_self g S)) _
    | one => exact fun _ => Iff.rfl
    | mul a b _ _ ha hb => exact fun z => (hb z).trans (ha (b z))
    | inv a _ ha =>
      intro z
      have h := (ha (a⁻¹ z)).symm
      rwa [Equiv.Perm.coe_inv, a.apply_symm_apply] at h
  have all (z : Ω) : z ∈ reached x S := by
    obtain ⟨g, hg, rfl⟩ := t x z
    exact (invariant g hg x).mp (base S)
  intro z w
  obtain ⟨a, ha, rfl⟩ := all z
  obtain ⟨b, hb, rfl⟩ := all w
  refine ⟨b * a⁻¹, mul_mem hb (inv_mem ha), ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, a.symm_apply_apply]

/-- At most d-1 actual conjugates in the local permutation group suffice. -/
theorem short_conjugate_list {d : ℕ} {P P₀ : Subgroup (Equiv.Perm (Fin d))}
    (rel : Relative P P₀) {a : Equiv.Perm (Fin d)} (ha : a ∈ P₀)
    (ne : a ≠ 1) {x : Fin d} (fix : a x = x) :
    ∃ S : Finset (Equiv.Perm (Fin d)),
      (∀ b ∈ S, ∃ g ∈ P, g * a * g⁻¹ = b) ∧ S.card ≤ d - 1 ∧
      Transitive (closure (S : Set (Equiv.Perm (Fin d)))) := by
  have trans := (relative_iff_pointFixer rel.1 rel.2.1 rel.2.2.1).mp rel a ha ne x fix
  obtain ⟨S, hS, card, t⟩ := short_transitive_list x _ trans
  rw [Fintype.card_fin] at card
  exact ⟨S, fun _ h => hS h, card, t⟩

end PSV
