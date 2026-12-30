module

public import GS.Joint
public import Mathlib.Order.Filter.AtTopBot.Finite

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section

variable {I : Type u} [Countable I]

theorem diagonal {Y : ℕ → Type v} [∀ i, Nonempty (Y i)] (P : I → ∀ i, Y i → Prop)
    (t : ∀ s : Finset I, ∀ᶠ i in along, ∃ y : Y i, ∀ j ∈ s, P j i y) :
    ∃ y : ∀ i, Y i, ∀ j, ∀ᶠ i in along, P j i (y i) := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let s (n : ℕ) := (Finset.range n).preimage f hf.injOn
  let R (i n : ℕ) := ∃ y : Y i, ∀ j ∈ s n, P j i y
  let k (i : ℕ) := Nat.findGreatest (R i) i
  have E (i : ℕ) : R i (k i) :=
    Nat.findGreatest_spec (Nat.zero_le i) ⟨Classical.arbitrary _,by simp [s]⟩
  refine ⟨fun i => (E i).choose,fun j => ?_⟩
  filter_upwards [t (s (f j + 1)),late (f j + 1)] with i hi l
  exact (E i).choose_spec j (Finset.mem_preimage.mpr (Finset.mem_range.mpr
    (Nat.le_findGreatest (P := R i) l hi)))

theorem extract (P : I → ℕ → Prop) (h : ∀ j, ∀ᶠ i in along, P j i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, ∀ᶠ i in atTop, P j (f i) := by
  classical
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat I
  let s (n : ℕ) := (Finset.range n).preimage g hg.injOn
  have ex (n : ℕ) : ∃ i, n ≤ i ∧ ∀ j ∈ s n, P j i :=
    ((late n).and ((eventually_all_finite (s n).finite_toSet).mpr
      (fun j _ => h j))).exists
  choose v hv tv using ex
  obtain ⟨φ,a,b⟩ := strictMono_subseq_of_id_le hv
  refine ⟨v ∘ φ,b,fun j => a.tendsto_atTop.eventually (p := fun i => P j (v i)) ?_⟩
  filter_upwards [eventually_gt_atTop (g j)] with i t
  exact tv i j (Finset.mem_preimage.mpr (Finset.mem_range.mpr t))

variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)

namespace Series

abbrev Test := (Node d × Node d) ⊕ (S.D × S.D)

def passes (a : S.Pair) : S.Test → Prop
  | .inl (x,y) => a.1 x = y
  | .inr (z,w) => a.2 z = w

def checks (i : ℕ) (g : (S.term i).G) : S.Test → Prop
  | .inl (x,y) => g • x = y
  | .inr (z,w) => g * S.rep z.val i * g⁻¹ = S.rep w.val i

def listed (B : S.Parts) (t : Finset S.Test) (i : ℕ) :=
  ∃ g ∈ B i, ∀ k ∈ t, S.checks i g k

def extendsTo (B : S.Parts) (t : Finset S.Test) :=
  ∃ a ∈ S.joint B, ∀ k ∈ t, S.passes a k

lemma transfer {a : S.Pair} {g : S.Seq} (r : S.Realizes g a) (k : S.Test) :
    S.passes a k ↔ ∀ᶠ i in along, S.checks i (g i) k := by
  rcases k with ⟨x,y⟩|⟨z,w⟩
  · exact ⟨fun t => (show a.1 x = y from t) ▸ r.1 x,fun m => S.mv_only (r.1 x) m⟩
  have h := S.conj_rep g z.val
  rw [r.2] at h
  change a.2 z = w ↔ ∀ᶠ i in along, g i * S.rep z.val i * (g i)⁻¹ = S.rep w.val i
  rw [Subtype.ext_iff,← S.rep_eq]
  exact ⟨fun m => (m.and h).mono (fun _ t => t.2.symm.trans t.1),
    fun m => (m.and h).mono (fun _ t => t.2.trans t.1)⟩

theorem extension (B : S.Parts) (t : Finset S.Test)
    (anchor : ∃ x y, Sum.inl (x,y) ∈ t) :
    S.extendsTo B t ↔ ∀ᶠ i in along, S.listed B t i := by
  constructor
  · rintro ⟨a,⟨g,r,b⟩,e⟩
    exact (b.and ((eventually_all_finite t.finite_toSet).mpr (fun k m =>
      (S.transfer r k).mp (e k m)))).mono fun i u => ⟨g i,u.1,u.2⟩
  intro l
  obtain ⟨g,m⟩ := uchoose (P := fun i g => g ∈ B i ∧ ∀ k ∈ t, S.checks i g k) l
  obtain ⟨x,y,h⟩ := anchor
  obtain ⟨a,r⟩ := S.realize (g := g) (x := x) (y := y) (m.mono fun _ e => e.2 _ h)
  exact ⟨a,⟨g,r,m.mono fun _ e => e.1⟩,fun k t => (S.transfer r k).mpr
    (m.mono fun _ e => e.2 k t)⟩

theorem recognize (B : S.Parts) (a : S.Pair)
    (e : ∀ t : Finset S.Test, (∀ k ∈ t, S.passes a k) → S.extendsTo B t) :
    a ∈ S.joint B := by
  classical
  let P (k : S.Test) (i : ℕ) (g : B i) := S.passes a k → S.checks i g.val k
  have r (t : Finset S.Test) : ∀ᶠ i in along, ∃ g : B i, ∀ k ∈ t, P k i g := by
    obtain ⟨b,⟨g,m,v⟩,t'⟩ := e (t.filter (S.passes a)) (fun k h => (Finset.mem_filter.mp h).2)
    have z : ∀ᶠ i in along, ∀ k ∈ t, S.passes a k → S.checks i (g i) k := by
      apply (eventually_all_finite t.finite_toSet).mpr
      intro k hk
      by_cases h : S.passes a k
      · exact ((S.transfer m k).mp (t' k (Finset.mem_filter.mpr ⟨hk,h⟩))).mono fun _ u _ => u
      exact Eventually.of_forall fun _ u => (h u).elim
    exact (v.and z).mono fun i u => ⟨⟨g i,u.1⟩,u.2⟩
  obtain ⟨g,hg⟩ := diagonal P r
  let k : S.Seq := fun i => (g i).val
  refine ⟨k,⟨fun x => (hg (.inl (x,a.1 x))).mono (fun _ t => t rfl),?_⟩,
    Eventually.of_forall fun i => (g i).property⟩
  intro z
  apply S.rep_eq.mp
  exact ((S.conj_rep k z.val).and (hg (.inr (z,a.2 z)))).mono fun _ t => t.1.trans (t.2 rfl)

end Series
end
end GS
