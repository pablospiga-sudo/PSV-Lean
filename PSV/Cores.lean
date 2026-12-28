module

public import PSV.Socle

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}

def radical (p : ℕ) (E : Subgroup G) : Subgroup G :=
  sSup {N | Inside E N ∧ IsPGroup p N}

lemma rad_char (p : ℕ) (E : Subgroup G) :
    normalizer (E : Set G) ≤ normalizer (radical p E : Set G) := by
  have incl (g : G) (hg : g ∈ normalizer (E : Set G)) :
      cj g (radical p E) ≤ radical p E := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sSup_le
    intro N n
    obtain ⟨nm, prim⟩ := (show Inside E N ∧ IsPGroup p N from n)
    exact Subgroup.map_le_iff_le_comap.mp (le_sSup (show cj g N ∈
      {T | Inside E T ∧ IsPGroup p T} from ⟨nm.move hg, prim.map _⟩))
  exact fun g hg => norm_of_cj (incl g hg) (incl _ (inv_mem hg))

lemma rad_inside (p : ℕ) (E : Subgroup G) : Inside E (radical p E) :=
  ⟨sSup_le fun _ h => (show Inside E _ ∧ IsPGroup p _ from h).1.1,
    E.le_normalizer.trans (rad_char p E)⟩

lemma le_rad (nm : Inside E H) (prim : IsPGroup p H) : H ≤ radical p E :=
  le_sSup (show H ∈ {N | Inside E N ∧ IsPGroup p N} from ⟨nm, prim⟩)

theorem rad_p (p : ℕ) (E : Subgroup G) : IsPGroup p (radical p E) := by
  obtain ⟨S⟩ := (Sylow.nonempty : Nonempty (Sylow p E))
  apply (S.isPGroup.map E.subtype).to_le
  apply sSup_le
  intro N n
  obtain ⟨nm, prim⟩ := (show Inside E N ∧ IsPGroup p N from n)
  let _ := (normal_subgroupOf_iff_le_normalizer nm.1).mpr nm.2
  have h := (prim.of_equiv (subgroupOfEquivOfLe nm.1).symm).le_sylow_of_normal S
  have t := Subgroup.map_mono (f := E.subtype) h
  rwa [subgroupOf_map_subtype, inf_of_le_left nm.1] at t

lemma rad_mono_normal (k : Inside E K) (p : ℕ) : radical p K ≤ radical p E :=
  le_rad ⟨(rad_inside p K).1.trans k.1, k.2.trans (rad_char _ _)⟩ (rad_p _ _)

lemma rad_eq (k : Inside E K) (le : radical p E ≤ K) : radical p E = radical p K :=
  le_antisymm (le_rad ⟨le, k.1.trans (rad_inside p E).2⟩ (rad_p _ _)) (rad_mono_normal k _)

lemma prime_element [Finite E] (p : ℕ) [Fact p.Prime] (h : p ∣ Nat.card E) :
    ∃ a : G, a ∈ E ∧ orderOf a = p := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p h
  exact ⟨a.val, a.property, (orderOf_injective E.subtype Subtype.coe_injective a).trans ha⟩

lemma prime_zpowers {a : G} (h : orderOf a = p) : IsPGroup p (zpowers a) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])

theorem no_ab_of_rad [Finite E] (h : ∀ p : ℕ, p.Prime → radical p E = ⊥) :
    NoAbelian E := by
  intro N nm ab
  let _ := finSub nm.1
  by_contra ne
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (mt (Subgroup.card_eq_one.mp) ne)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha,ord⟩ := prime_element p dvd
  have norm : Inside N (zpowers a) :=
    ⟨zpowers_le.mpr ha, ab.trans ((centralizer_le (show (zpowers a : Set G) ⊆ N from
      zpowers_le.mpr ha)).trans (centralizer_le_normalizer _))⟩
  have small := (le_rad norm (prime_zpowers ord)).trans (rad_mono_normal nm p)
  rw [h p hp] at small
  have e := zpowers_eq_bot.mp (eq_bot_iff.mpr small)
  rw [e, orderOf_one] at ord
  exact hp.ne_one ord.symm

lemma cent_zero (k : Inside E K) (no : NoAbelian E)
    (cent : E ⊓ centralizer (K : Set G) ≤ K) :
    E ⊓ centralizer (K : Set G) = ⊥ :=
  no _ k.cent (inf_le_right.trans (centralizer_le cent))

/-- If E has no normal p-subgroup for any prime, the socle is characteristic
from both endpoints. Here U and V need not normalize E. -/
theorem radical_exists [Finite E] (ne : E ≠ ⊥)
    {K' U V : Subgroup G} (k : Inside E K) (k' : Inside E K')
    (c : E ⊓ centralizer (K : Set G) ≤ K) (c' : E ⊓ centralizer (K' : Set G) ≤ K')
    (nx : U ≤ normalizer (K : Set G)) (ny : V ≤ normalizer (K' : Set G))
    (stop : ∀ D : Subgroup G, D ≤ E → U ≤ normalizer (D : Set G) →
      V ≤ normalizer (D : Set G) → D = ⊥) :
    ∃ p : ℕ, p.Prime ∧ radical p E ≠ ⊥ := by
  by_contra! h
  have no := no_ab_of_rad h
  have e := stop (soc E) (soc_inside E).1
    (by rw [soc_eq k no (cent_zero k no c)]; exact nx.trans (soc_char K))
    (by rw [soc_eq k' no (cent_zero k' no c')]; exact ny.trans (soc_char K'))
  obtain ⟨M,m,_⟩ := atom_below (show Inside E E from ⟨le_rfl, E.le_normalizer⟩) ne
  exact ne_by_le m.2.1 (le_sSup (show M ∈ {N | AtomIn E N} from m)) e

end PSV
