module

public import GS.Compression

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [Clean G]

namespace LC
open Filter
def bands (g : G) (a : LC G) (i : ℕ) := g^i • (a ⊓ (g • a)ᶜ)
variable {a : LC G}
lemma band_form (g : G) (a : LC G) (i : ℕ) :
    bands g a i = g^i • a ⊓ (g^(i+1) • a)ᶜ := by
  rw [bands,move_meet,move_c,pow_succ,mul_smul]

lemma band_live (l : g • a < a) (i : ℕ) : bands g a i ≠ ⊥ := by
  intro e
  have b := MulAction.injective (g^i) (e.trans (move_zero _).symm)
  exact l.not_ge ((criterion _ _).mpr ((inf_comm _ _).trans b))

lemma band_sep (l : g • a < a) {i j : ℕ} (e : i ≠ j) : bands g a i ⊓ bands g a j = ⊥ := by
  have mono : Antitone (fun n : ℕ => g^n • a) :=
    antitone_nat_of_succ_le fun n => by
      rw [pow_succ,mul_smul]
      exact (move_le _ _ _).mpr l.le
  have z (r s : ℕ) (h : r < s) : bands g a r ⊓ bands g a s = ⊥ := by
    rw [band_form,band_form]
    exact eq_bot_iff.mpr ((inf_le_inf inf_le_right (inf_le_left.trans (mono h))).trans_eq
      (compl_inf_self _))
  exact e.lt_or_gt.elim (z i j) (fun h => (inf_comm _ _).trans (z j i h))

theorem support_tail (o : CO U) (faith : FaithOn U) (l : g • a < a)
    (w : IsOpen (W : Set G)) :
    ∀ᶠ i in atTop, ∀ b ∈ U, Supported b (bands g a i) → b ∈ W := by
  obtain ⟨P,p⟩ := partition o faith w
  have f : ∀ᶠ i in atTop, ∀ z ∈ P, ¬ z ≤ bands g a i := by
    refine (eventually_all_finite p.fin).mpr fun z m => ?_
    by_cases h : ∃ i, z ≤ bands g a i
    · obtain ⟨i,u⟩ := h
      exact (eventually_gt_atTop i).mono fun _ e v => p.nonzero _ m
        (eq_bot_iff.mpr ((le_inf u v).trans_eq (band_sep l e.ne)))
    exact Eventually.of_forall fun j t => h ⟨j,t⟩
  filter_upwards [f] with i h b u k
  by_contra n
  obtain ⟨z,m,e⟩ := p.found u k n
  exact h z m e.le

lemma separated_commute (faith : FaithOn U) {b h : G} {x y : LC G} (p : b ∈ U) (q : h ∈ U)
    (r : Supported b x) (s : Supported h y) (d : x ⊓ y = ⊥) : Commute b h := by
  apply inv_mul_eq_one.mp
  apply faith _ (mul_mem (inv_mem (mul_mem p q)) (mul_mem q p))
  intro z
  rw [mul_smul,inv_smul_eq_iff,mul_smul,mul_smul]
  exact (r.commutes s d z).symm

/-- A single rigid subgroup gives a row staying in U and tending uniformly to 1. -/
theorem disjoint_row (o : CO U) (faith : FaithOn U) (l : g • a < a) :
    ∃ D : Subgroup G, LocN D ∧ IsCompact (D : Set G) ∧ Infinite D ∧
      (∀ i j : ℕ, i ≠ j → cj (g^i) D ≤ centralizer (cj (g^j) D : Set G)) ∧
      ∀ V : Subgroup G, IsOpen (V : Set G) → ∀ᶠ i : ℕ in atTop, cj (g^i) D ≤ V := by
  let V := U.comap (MulAut.conj g).toMonoidHom
  have vo : IsOpen (V : Set G) := o.2.preimage
    (show Continuous (fun x : G => g*x*g⁻¹) from (continuous_const.mul continuous_id).mul_const _)
  obtain ⟨i,h⟩ := eventually_atTop.mp (support_tail o faith l vo)
  let D := rigid U (bands g a i)
  have sup (n : ℕ) {b : G} (m : b ∈ cj (g^n) D) : Supported b (bands g a (n+i)) := by
    rintro z hz
    obtain ⟨k,u,rfl⟩ := m
    have e : bands g a (n+i) = g^n • bands g a i := by rw [bands,pow_add,mul_smul];rfl
    rw [e] at hz
    exact (rigid_support u).translate _ _ hz
  have inside (n : ℕ) : cj (g^n) D ≤ U := by
    induction n with
    | zero => rw [pow_zero,cj_one];exact inf_le_left
    | succ n ih =>
      rw [pow_succ',cj_mul]
      rintro _ ⟨b,m,rfl⟩
      exact h (n+i) (Nat.le_add_left _ _) b (ih m) (sup n m)
  refine ⟨D,rigid_loc o _,rigid_compact o _,rigid_infinite o (band_live l i),?_,?_⟩
  · intro j k e b m
    exact mem_centralizer_iff.mpr fun w u => (separated_commute faith (inside k u)
      (inside j m) (sup k u) (sup j m) (band_sep l (by omega))).eq
  intro W w
  obtain ⟨r,f⟩ := eventually_atTop.mp (support_tail o faith l w)
  exact (eventually_ge_atTop r).mono fun n hn b m =>
    f (n+i) (by omega) b (inside n m) (sup n m)

end LC
end
end GS
