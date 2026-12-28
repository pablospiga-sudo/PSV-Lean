module

public import PSV.Series
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section

def largeU := Ultrafilter.of (atTop : Filter ℕ)
abbrev along := (largeU : Filter ℕ)

lemma late (n : ℕ) : ∀ᶠ i in along, n ≤ i :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le atTop)

lemma une {p : ℕ → Prop} : (∀ᶠ i in along, ¬p i) ↔ ¬∀ᶠ i in along, p i :=
  Ultrafilter.eventually_not

/-- Finite tests separate any given finite family simultaneously. -/
lemma finite_test {I : Type u} [Finite I] {Y : ℕ → Type v} (f : I → ∀ i, Y i)
    (sep : ∀ a b, (∀ᶠ i in along, f a i = f b i) → a = b) :
    ∀ᶠ i in along, Function.Injective (fun a => f a i) := by
  simp only [Function.Injective,eventually_all]
  intro a b
  exact Ultrafilter.eventually_imp.mpr (fun h => Eventually.of_forall fun _ => sep a b h)

lemma bound_test {I : Type u} {Y : ℕ → Type v} (f : I → ∀ i, Y i)
    (sep : ∀ a b, (∀ᶠ i in along, f a i = f b i) → a = b)
    {k : ℕ} (size : ∀ᶠ i in along, Finite (Y i) ∧ Nat.card (Y i) ≤ k) :
    Finite I ∧ Nat.card I ≤ k := by
  have aux {J : Type u} [Finite J] (e : J ↪ I) : Nat.card J ≤ k := by
    obtain ⟨i,⟨fi,b⟩,inj⟩ := (size.and (finite_test (fun a => f (e a))
      (fun a b t => e.injective (sep _ _ t)))).exists
    exact (Nat.card_le_card_of_injective _ inj).trans b
  have fi : Finite I := by
    by_contra nf
    let _ : Infinite I := ⟨nf⟩
    let e := Infinite.natEmbedding I
    have low (a b : Fin (k+1)) (h : ∀ᶠ i in along, f (e a) i = f (e b) i) : a = b :=
      Fin.ext (e.injective (sep _ _ h))
    obtain ⟨i,⟨fi,b⟩,inj⟩ := (size.and (finite_test _ low)).exists
    have t := (Nat.card_le_card_of_injective _ inj).trans b
    rw [Nat.card_fin] at t
    omega
  exact ⟨fi,aux (Function.Embedding.refl _)⟩

lemma uchoose {Y : ℕ → Type v} [∀ i, Nonempty (Y i)] {P : ∀ i, Y i → Prop}
    (h : ∀ᶠ i in along, ∃ y, P i y) : ∃ f : ∀ i, Y i, ∀ᶠ i in along, P i (f i) := by
  classical
  refine ⟨fun i => Classical.epsilon (P i),h.mono fun _ t => Classical.epsilon_spec t⟩

variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)

namespace Series

abbrev Seq := ∀ n : ℕ, (S.term n).G

def vanish : Subgroup S.Seq where
  carrier := {g | ∀ᶠ i in along, g i = 1}
  one_mem' := Eventually.of_forall (fun _ => rfl)
  mul_mem' {a b} u v := (Eventually.and u v).mono (fun i t =>
    show a i * b i = 1 by rw [t.1,t.2,one_mul])
  inv_mem' {a} u := Eventually.mono u (fun i t => show (a i)⁻¹ = 1 by rw [t,inv_one])

instance van_normal : S.vanish.Normal where
  conj_mem a ha b := Eventually.mono ha (fun i t => show b i * a i * (b i)⁻¹ = 1 by
    rw [t,mul_one,mul_inv_cancel])

abbrev Q := S.Seq ⧸ S.vanish

def cls : S.Seq →* S.Q := QuotientGroup.mk' S.vanish

lemma same {a b : S.Seq} : S.cls a = S.cls b ↔ ∀ᶠ i in along, a i = b i := by
  rw [show S.cls a = S.cls b ↔ a / b ∈ S.vanish from QuotientGroup.eq_iff_div_mem]
  change (∀ᶠ i in along, a i / b i = 1) ↔ _
  simp only [div_eq_one]

def rep (a : S.Q) : S.Seq := (QuotientGroup.mk_surjective a).choose

lemma repr (a : S.Q) : S.cls (S.rep a) = a := (QuotientGroup.mk_surjective a).choose_spec

lemma rep_mk (g : S.Seq) : ∀ᶠ i in along, S.rep (S.cls g) i = g i :=
  S.same.mp (S.repr _)

lemma rep_one : ∀ᶠ i in along, S.rep 1 i = 1 :=
  S.same.mp ((S.repr 1).trans (map_one _).symm)

lemma rep_mul (a b : S.Q) : ∀ᶠ i in along, S.rep (a*b) i = S.rep a i * S.rep b i :=
  (S.same (a := S.rep (a*b)) (b := S.rep a * S.rep b)).mp (by rw [map_mul,repr,repr,repr])

lemma rep_inv (a : S.Q) : ∀ᶠ i in along, S.rep a⁻¹ i = (S.rep a i)⁻¹ :=
  (S.same (a := S.rep a⁻¹) (b := (S.rep a)⁻¹)).mp (by rw [map_inv,repr,repr])

lemma rep_eq {a b : S.Q} : (∀ᶠ i in along, S.rep a i = S.rep b i) ↔ a = b := by
  rw [← S.same,repr,repr]

abbrev Parts := ∀ i, Subgroup (S.term i).G

def keep (B : S.Parts) : Subgroup S.Q where
  carrier := {a | ∀ᶠ i in along, S.rep a i ∈ B i}
  one_mem' := S.rep_one.mono fun _ h => h.symm ▸ one_mem _
  mul_mem' {a b} m k := ((S.rep_mul a b).and (Eventually.and m k)).mono fun _ t =>
    t.1.symm ▸ mul_mem t.2.1 t.2.2
  inv_mem' {a} m := ((S.rep_inv a).and m).mono fun _ t => t.1.symm ▸ inv_mem t.2

lemma in_keep {B : S.Parts} {a : S.Q} : a ∈ S.keep B ↔ ∀ᶠ i in along, S.rep a i ∈ B i := Iff.rfl

lemma mk_keep {B : S.Parts} {g : S.Seq} : S.cls g ∈ S.keep B ↔ ∀ᶠ i in along, g i ∈ B i := by
  rw [in_keep]
  exact ⟨fun h => (h.and (S.rep_mk g)).mono (fun _ t => t.2 ▸ t.1),
    fun h => (h.and (S.rep_mk g)).mono (fun _ t => t.2.symm ▸ t.1)⟩

lemma keep_le {B C : S.Parts} (h : ∀ᶠ i in along, B i ≤ C i) : S.keep B ≤ S.keep C :=
  fun _ m => S.in_keep.mpr ((h.and (S.in_keep.mp m)).mono fun _ t => t.1 t.2)

end Series
end
end PSV
