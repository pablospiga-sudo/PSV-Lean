module

public import PSV.Triple

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Operators
open Module
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]
  {ι : Type w} {A : ι → Subalgebra K R}

variable {M N : ℕ}

def Transversal (s : Finset (Fin M × Fin N)) (f : Fin M → Fin N) :=
  (s.image Prod.fst).card = 3 ∧ ∀ p ∈ s, f p.1 = p.2

/-- Count functions by recording a forbidden triple on their graph and the
values on the remaining coordinates. -/
theorem avoid (U : Finset (Finset (Fin M × Fin N))) (m : 3 ≤ M)
    (small : U.card < N^3) :
    ∃ f : Fin M → Fin N, ∀ s ∈ U, ¬Transversal s f := by
  classical
  by_contra! h
  let T := U.filter fun s => (s.image Prod.fst).card = 3
  have b (f : Fin M → Fin N) : ∃ s : ↥T, ∀ p ∈ s.val, f p.1 = p.2 := by
    obtain ⟨s,u,r,e⟩ := h f
    exact ⟨⟨s,Finset.mem_filter.mpr ⟨u,r⟩⟩,e⟩
  choose bad hit using b
  let rest (s : ↥T) := {i : Fin M // i ∉ s.val.image Prod.fst}
  have count (s : ↥T) : Fintype.card (rest s) = M - 3 := by
    have e : (s.val.image Prod.fst).card = 3 := (Finset.mem_filter.mp s.property).2
    have hc := Fintype.card_subtype_compl (fun i => i ∈ s.val.image Prod.fst)
    change Fintype.card (rest s) = Fintype.card (Fin M) - Fintype.card ↥(s.val.image Prod.fst) at hc
    rwa [Fintype.card_fin,Fintype.card_coe,e] at hc
  let idx (s : ↥T) : rest s ≃ Fin (M-3) := Fintype.equivFinOfCardEq (count s)
  let code (f : Fin M → Fin N) : ↥T × (Fin (M-3) → Fin N) :=
    (bad f,fun j => f ((idx (bad f)).symm j).val)
  have inj : Function.Injective code := by
    intro f g e
    have u : bad f = bad g := congrArg Prod.fst e
    have v : (fun j => f ((idx (bad f)).symm j).val) =
        (fun j => g ((idx (bad g)).symm j).val) := congrArg Prod.snd e
    rw [← u] at v
    funext i
    by_cases w : i ∈ (bad f).val.image Prod.fst
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp w
      exact (hit f p hp).trans (hit g p (u ▸ hp)).symm
    · have l := congrFun v (idx (bad f) ⟨i,w⟩)
      simpa only [Equiv.symm_apply_apply] using l
  have e := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at e
  have np : 0 < N := by
    have e' : 0 < N^3 := (Nat.zero_le _).trans_lt small
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h'] at e'
    simp at e'
  have eq : N^M = N^3 * N^(M-3) := by rw [← pow_add,Nat.add_sub_of_le m]
  rw [eq] at e
  exact small.not_ge ((Nat.le_of_mul_le_mul_right e (Nat.pow_pos np)).trans
    (Finset.card_filter_le _ _))

theorem select [Module.Finite K R] {B : Fin M × Fin N → Subalgebra K R} (cross : Cross B)
    (m : 3 ≤ M) (small : finrank K R < N^3) :
    ∃ f : Fin M → Fin N, Vanish fun i => B (i,f i) := by
  obtain ⟨f,h⟩ := avoid (badSet B) m (lt_of_le_of_lt (bad_bound cross) small)
  refine ⟨f,?_⟩
  intro i j k p q r
  by_contra e
  refine h {(i,f i),(j,f j),(k,f k)} ((bad_iff _).mpr
    ⟨_,_,_,fun x => p (congrArg Prod.fst x),fun x => q (congrArg Prod.fst x),
      fun x => r (congrArg Prod.fst x),rfl,e⟩) ?_
  constructor
  · simp [p,q,r]
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> rfl

end Operators
end
end PSV

