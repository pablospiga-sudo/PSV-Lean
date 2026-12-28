module

public import PSV.Centralizer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G}

/-- Normality inside E, with both groups viewed as subgroups of G. -/
def Inside (E M : Subgroup G) : Prop := M ≤ E ∧ E ≤ normalizer (M : Set G)

def AtomIn (E M : Subgroup G) : Prop :=
  Inside E M ∧ M ≠ ⊥ ∧ ∀ N, Inside E N → N ≤ M → N ≠ ⊥ → M ≤ N

def soc (E : Subgroup G) := sSup {M | AtomIn E M}

abbrev cj (g : G) (M : Subgroup G) := M.map (MulAut.conj g).toMonoidHom

lemma finSub (h : H ≤ E) [Finite E] : Finite H :=
  Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

lemma cj_id {g : G} (h : g ∈ normalizer (M : Set G)) : cj g M = M :=
  mem_normalizer_iff_map_conj_eq.mp h

lemma cj_mono (g : G) (h : H ≤ E) : cj g H ≤ cj g E := map_mono h

lemma cj_cancel (g : G) (H : Subgroup G) : cj g (cj g⁻¹ H) = H := by
  ext z
  simp only [cj, mem_map_equiv, MulAut.conj_symm_apply, inv_inv,
    mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

lemma cj_ne (g : G) (h : H ≠ ⊥) : cj g H ≠ ⊥ := by
  intro e
  have t := cj_mono g⁻¹ (show cj g H ≤ ⊥ by rw [e])
  rw [show cj g⁻¹ (cj g H) = H by simpa using cj_cancel g⁻¹ H] at t
  exact h (eq_bot_iff.mpr (by simpa [cj] using t))

lemma norm_of_cj {g : G} (h : cj g M ≤ M) (h' : cj g⁻¹ M ≤ M) :
    g ∈ normalizer (M : Set G) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  apply le_antisymm h
  exact (cj_cancel g M).symm.le.trans (cj_mono g h')

lemma Inside.move (h : Inside E M) {g : G} (hg : g ∈ normalizer (E : Set G)) :
    Inside E (cj g M) := by
  refine ⟨(cj_mono g h.1).trans_eq (cj_id hg), ?_⟩
  intro k hk
  have km := h.2 ((mem_normalizer_iff''.mp hg k).mp hk)
  apply mem_normalizer_iff.mpr
  intro z
  simp only [cj, mem_map_equiv, map_mul, map_inv]
  exact mem_normalizer_iff.mp km _

lemma AtomIn.move (h : AtomIn E M) {g : G} (hg : g ∈ normalizer (E : Set G)) :
    AtomIn E (cj g M) := by
  refine ⟨h.1.move hg, cj_ne g h.2.1, ?_⟩
  intro U n le ne
  have pull := cj_mono g⁻¹ le
  rw [show cj g⁻¹ (cj g M) = M by simpa using cj_cancel g⁻¹ M] at pull
  exact (cj_mono g (h.2.2 _ (n.move (inv_mem hg)) pull (cj_ne _ ne))).trans_eq
    (cj_cancel g U)

lemma atom_below [Finite E] (h : Inside E K) (ne : K ≠ ⊥) :
    ∃ M, AtomIn E M ∧ M ≤ K := by
  classical
  let P (n : ℕ) := ∃ M : Subgroup G, Inside E M ∧ M ≤ K ∧ M ≠ ⊥ ∧ Nat.card M = n
  have ex : ∃ n, P n := ⟨_, K, h, le_rfl, ne, rfl⟩
  obtain ⟨M, m, l, n, card⟩ := Nat.find_spec ex
  refine ⟨M, ⟨m, n, ?_⟩, l⟩
  intro N a b c
  let _ := finSub m.1
  exact (eq_of_le_of_card_ge b (card.le.trans (Nat.find_min' ex
    ⟨N, a, b.trans l, c, rfl⟩))).symm.le

lemma Inside.inter (h : Inside E M) (k : Inside E N) : Inside E (M ⊓ N) := by
  refine ⟨inf_le_left.trans h.1, ?_⟩
  intro g hg
  apply mem_normalizer_iff.mpr
  intro z
  exact and_congr (mem_normalizer_iff.mp (h.2 hg) z) (mem_normalizer_iff.mp (k.2 hg) z)

lemma Inside.cent (h : Inside E M) : Inside E (E ⊓ centralizer (M : Set G)) := by
  refine ⟨inf_le_left, ?_⟩
  intro g hg
  apply mem_normalizer_iff.mpr
  intro z
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  refine and_congr (mem_normalizer_iff.mp (E.le_normalizer hg) _) ?_
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro f w hw
    have e := f _ ((mem_normalizer_iff''.mp (h.2 hg) w).mp hw)
    have t := congrArg (fun b => g * b * g⁻¹) e
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using t
  · intro f w hw
    have e := f _ ((mem_normalizer_iff.mp (h.2 hg) w).mp hw)
    have t := congrArg (fun b => g⁻¹ * b * g) e
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using t

lemma disjoint_commute (a : Inside E M) (b : Inside E N) (e : M ⊓ N = ⊥) :
    N ≤ centralizer (M : Set G) := by
  intro n hn
  apply mem_centralizer_iff.mpr
  intro m hm
  have t : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ N := by
    refine ⟨?_, N.mul_mem ((mem_normalizer_iff.mp (b.2 (a.1 hm)) n).mp hn) (N.inv_mem hn)⟩
    rw [mul_assoc, mul_assoc]
    exact M.mul_mem hm (by
      rw [← mul_assoc]
      exact (mem_normalizer_iff.mp (a.2 (b.1 hn)) _).mp (M.inv_mem hm))
  rwa [e, mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at t

lemma soc_char (E : Subgroup G) : normalizer (E : Set G) ≤ normalizer (soc E : Set G) := by
  have incl (g : G) (hg : g ∈ normalizer (E : Set G)) : cj g (soc E) ≤ soc E := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sSup_le
    intro M h
    exact Subgroup.map_le_iff_le_comap.mp (le_sSup (show cj g M ∈ {N | AtomIn E N} from
      AtomIn.move h hg))
  exact fun g hg => norm_of_cj (incl g hg) (incl _ (inv_mem hg))

lemma soc_inside (E : Subgroup G) : Inside E (soc E) :=
  ⟨sSup_le fun _ h => (show AtomIn E _ from h).1.1, E.le_normalizer.trans (soc_char E)⟩


lemma ne_by_le (ne : M ≠ ⊥) (h : M ≤ N) : N ≠ ⊥ :=
  fun e => ne (eq_bot_iff.mpr (h.trans e.le))

lemma atom_in_or_central (m : AtomIn E M) (k : Inside E K) :
    M ≤ K ∨ M ≤ centralizer (K : Set G) := by
  by_cases e : M ⊓ K = ⊥
  · exact Or.inr (le_centralizer_iff.mp (disjoint_commute m.1 k e))
  exact Or.inl ((m.2.2 _ (m.1.inter k) inf_le_left e).trans inf_le_right)

def NoAbelian (E : Subgroup G) : Prop :=
  ∀ N, Inside E N → N ≤ centralizer (N : Set G) → N = ⊥

lemma cent_soc [Finite E] (no : NoAbelian E) : E ⊓ centralizer (soc E : Set G) = ⊥ := by
  by_contra ne
  obtain ⟨M, m, l⟩ := atom_below (soc_inside E).cent ne
  have sm : M ≤ soc E := le_sSup (show M ∈ {N | AtomIn E N} from m)
  exact m.2.1 (no M m.1 ((l.trans inf_le_right).trans (centralizer_le sm)))

/-- The two socles as subgroups of G. It suffices to control the centralizer
of the entire socle. No decomposition into a direct product is required. -/
theorem soc_eq [Finite E] (k : Inside E K) (no : NoAbelian E)
    (cent : E ⊓ centralizer (K : Set G) = ⊥) : soc E = soc K := by
  let _ := finSub k.1
  have inside (M : Subgroup G) (m : AtomIn E M) : Inside K M := by
    refine ⟨?_, k.1.trans m.1.2⟩
    exact (atom_in_or_central m k).resolve_right (fun l =>
      ne_by_le m.2.1 (le_inf m.1.1 l) cent)
  apply le_antisymm
  · apply sSup_le
    intro M h
    have m : AtomIn E M := h
    obtain ⟨P, p, l⟩ := atom_below (inside _ m) m.2.1
    have n : Inside E (soc K) :=
      ⟨(soc_inside K).1.trans k.1, k.2.trans (soc_char K)⟩
    have sub : P ≤ soc K := le_sSup (show P ∈ {N | AtomIn K N} from p)
    exact (m.2.2 _ (m.1.inter n) inf_le_left
      (ne_by_le p.2.1 (le_inf l sub))).trans inf_le_right
  · apply sSup_le
    intro M h
    have m : AtomIn K M := h
    by_contra bad
    have commute : soc E ≤ centralizer (M : Set G) := by
      apply sSup_le
      intro N n
      have l : N ≤ soc E := le_sSup n
      exact le_centralizer_iff.mp ((atom_in_or_central m (inside _ n)).resolve_left
        (fun j => bad (j.trans l)))
    exact ne_by_le m.2.1 (le_inf (m.1.1.trans k.1) (le_centralizer_iff.mp commute))
      (cent_soc no)

end PSV
