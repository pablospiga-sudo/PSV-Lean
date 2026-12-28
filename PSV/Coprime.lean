module

public import PSV.Cores

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}

/-- Conjugation on any invariant subset, including a coset. -/
@[instance_reducible] def actOn (H : Subgroup G) (X : Set G)
    (inv : ∀ t ∈ H, ∀ b ∈ X, t * b * t⁻¹ ∈ X) : MulAction H X where
  smul t b := ⟨t.val * b.val * t.val⁻¹, inv _ t.property _ b.property⟩
  one_smul b := Subtype.ext (show (1 : G) * b.val * 1⁻¹ = b.val by simp)
  mul_smul t u b := Subtype.ext (show (t.val*u.val)*b.val*(t.val*u.val)⁻¹ =
    t.val*(u.val*b.val*u.val⁻¹)*t.val⁻¹ by simp only [mul_inv_rev, mul_assoc])

lemma fix_cent {X : Set G} (inv : ∀ t ∈ H, ∀ b ∈ X, t * b * t⁻¹ ∈ X) {b : X}
    (h : let _ := actOn H X inv; b ∈ fixedPoints H X) : b.val ∈ centralizer (H : Set G) := by
  let _ := actOn H X inv
  apply mem_centralizer_iff.mpr
  intro t ht
  have e : t * b.val * t⁻¹ = b.val := congrArg Subtype.val
    (mem_fixedPoints.mp h (⟨t,ht⟩ : H))
  exact mul_inv_eq_iff_eq_mul.mp e

/-- A direct coprime correction. S and K are normal in E. A q-subgroup T
of K, q different from p, fixes an element in each fibre of S → E/K. -/
theorem correct [Fact p.Prime] [Fact q.Prime] (diff : p ≠ q)
    {S T : Subgroup G} [Finite S] (k : Inside E K) (n : Inside E S)
    (ps : IsPGroup p S) (t : T ≤ K) (qt : IsPGroup q T) {s : G} (hs : s ∈ S) :
    ∃ b ∈ S, b * s⁻¹ ∈ K ∧ b ∈ centralizer (T : Set G) := by
  let X : Set G := {b | b ∈ S ∧ b * s⁻¹ ∈ K}
  have stable : ∀ a ∈ T, ∀ b ∈ X, a * b * a⁻¹ ∈ X := by
    intro a ha b hb
    have mem := t ha
    refine ⟨(mem_normalizer_iff.mp (n.2 (k.1 mem)) b).mp hb.1, ?_⟩
    have u := (mem_normalizer_iff.mp (k.2 (n.1 hb.1)) _).mp (K.inv_mem mem)
    have v := K.mul_mem (K.mul_mem mem u) hb.2
    simpa only [mul_assoc, inv_mul_cancel_left] using v
  let f : X ≃ ↥(S ⊓ K : Subgroup G) :=
    { toFun := fun b => ⟨_, S.mul_mem b.property.1 (S.inv_mem hs), b.property.2⟩
      invFun := fun a => ⟨_, S.mul_mem a.property.1 hs, by
        rw [mul_inv_cancel_right]
        exact a.property.2⟩
      left_inv := fun _ => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := fun _ => Subtype.ext (mul_inv_cancel_right _ _) }
  let _ := actOn T X stable
  have qnd : ¬ q ∣ Nat.card X := by
    rw [Nat.card_congr f]
    let _ := finSub (show S ⊓ K ≤ S from inf_le_left)
    obtain ⟨i,hi⟩ := (ps.to_le (show S ⊓ K ≤ S from inf_le_left)).exists_card_eq
    rw [hi]
    have hq : q.Prime := Fact.out
    have hp : p.Prime := Fact.out
    exact fun dvd => diff (((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow dvd)).symm)
  obtain ⟨b,hb⟩ := qt.nonempty_fixed_point_of_prime_not_dvd_card X qnd
  exact ⟨b.val, b.property.1, b.property.2, fix_cent stable hb⟩

lemma prime_reduction [Finite E] (hp : p.Prime)
    (h : ∀ q : ℕ, q.Prime → q ≠ p → ∀ T : Subgroup G,
      T ≤ E → IsPGroup q T → T = ⊥) : IsPGroup p E := by
  apply (isPGroup_iff_primeFactors_card_subset hp.ne_zero).mpr
  intro q hq
  have prim := Nat.prime_of_mem_primeFactors hq
  by_cases eq : q = p
  · subst q
    exact (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hp.ne_zero⟩)
  let _ : Fact q.Prime := ⟨prim⟩
  obtain ⟨a,ha,ord⟩ := prime_element q (Nat.dvd_of_mem_primeFactors hq)
  have e := zpowers_eq_bot.mp (h q prim eq _ (zpowers_le.mpr ha) (prime_zpowers ord))
  rw [e, orderOf_one] at ord
  exact (prim.ne_one ord.symm).elim

end PSV
