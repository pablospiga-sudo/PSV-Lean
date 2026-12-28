module

public import PSV.CommIdeal
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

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

def bracket (K : Type u) [Field K] [Algebra K R] (b : R) : R →ₗ[K] R where
  toFun x := x*b-b*x
  map_add' x y := by simp only [add_mul,mul_add]; abel
  map_smul' c x := by simp only [smul_mul_assoc,mul_smul_comm,smul_sub,RingHom.id_apply]

lemma br_left {x b : R} (e : Commute x b) (y : R) :
    bracket K b (x*y) = x*bracket K b y := by
  change x*y*b - b*(x*y) = x*(y*b-b*y)
  rw [mul_sub,mul_assoc,e.symm.left_comm]

lemma br_right {y b : R} (e : Commute y b) (x : R) :
    bracket K b (x*y) = bracket K b x*y := by
  change x*y*b - b*(x*y) = (x*b-b*x)*y
  rw [sub_mul,mul_assoc,e.eq,mul_assoc,mul_assoc]

lemma br_zero {x b : R} (e : Commute x b) : bracket K b x = 0 := sub_eq_zero.mpr e.eq

lemma br_keep {x b c : R} (e : Commute x c) (h : Commute b c) :
    Commute (bracket K b x) c := (e.mul_left h).sub_left (h.mul_left e)

variable [DecidableEq ι]

def Bad (A : ι → Subalgebra K R) (s : Finset ι) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ s = {i,j,k} ∧ D (A i) * D (A j) * D (A k) ≠ ⊥

def Outside (A : ι → Subalgebra K R) (s : Finset ι) (x : R) :=
  ∀ i ∉ s, ∀ b ∈ A i, Commute x b

lemma Bad.size {s : Finset ι} (h : Bad A s) : s.card = 3 := by
  obtain ⟨i,j,k,p,q,r,rfl,_⟩ := h
  simp [p,q,r]

lemma distinguish (cross : Cross A) {s : Finset ι} (h : Bad A s) :
    ∃ (x : R) (f : R →ₗ[K] R), Outside A s x ∧ f x ≠ 0 ∧
      ∀ t : Finset ι, t.card = 3 → s ≠ t → ∀ y, Outside A t y → f y = 0 := by
  obtain ⟨i,j,k,p,q,r,rfl,ne⟩ := h
  rw [ne_eq,vanish_iff] at ne
  push Not at ne
  obtain ⟨x,hx,y,hy,z,hz,n⟩ := ne
  obtain ⟨a,ha,b,hb,n₁⟩ := strip (x := 1) (y := y*z) hx
    (fun _ _ => Commute.one_left _)
    (fun _ hu => (cross p.symm (D_mem hy) hu).mul_left (cross q.symm (D_mem hz) hu))
    (by rwa [one_mul,← mul_assoc])
  rw [one_mul,← mul_assoc] at n₁
  obtain ⟨c,hc,d,hd,n₂⟩ := strip hy
    (fun _ hu => cross p (D_mem (D_comm ha hb)) hu)
    (fun _ hu => cross r.symm (D_mem hz) hu) n₁
  obtain ⟨e,he,f,hf,n₃⟩ := strip (y := 1) hz
    (fun _ hu => (cross q (D_mem (D_comm ha hb)) hu).mul_left
      (cross r (D_mem (D_comm hc hd)) hu))
    (fun _ _ => Commute.one_left _) (by rwa [mul_one])
  rw [mul_one] at n₃
  refine ⟨a*c*e, (bracket K f).comp ((bracket K d).comp (bracket K b)), ?_, ?_, ?_⟩
  · intro l hl u hu
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
    exact ((cross (Ne.symm hl.1) ha hu).mul_left (cross (Ne.symm hl.2.1) hc hu)).mul_left
      (cross (Ne.symm hl.2.2) he hu)
  · simp only [LinearMap.comp_apply,br_right (cross q.symm he hb),
      br_right (cross p.symm hc hb),br_right (cross r.symm he hd)]
    have u : bracket K b a ∈ A i := D_mem (D_comm ha hb)
    have v : bracket K d c ∈ A j := D_mem (D_comm hc hd)
    rw [br_left (cross p u hd), br_left ((cross q u hf).mul_left (cross r v hf))]
    exact n₃
  · intro t ht hn w hw
    simp only [LinearMap.comp_apply]
    by_cases hi : i ∈ t
    · by_cases hj : j ∈ t
      · have hk : k ∉ t := fun hk => hn (Finset.eq_of_subset_of_card_le
          (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl <;> assumption) (by simp [ht,p,q,r]))
        exact br_zero (br_keep (br_keep (hw k hk f hf) (cross q hb hf)) (cross r hd hf))
      · rw [br_zero (br_keep (hw j hj d hd) (cross p hb hd)),map_zero]
    · rw [br_zero (hw i hi b hb),map_zero,map_zero]

def badSet [Fintype ι] (A : ι → Subalgebra K R) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (Bad A)

lemma bad_iff [Fintype ι] (s : Finset ι) : s ∈ badSet A ↔ Bad A s := by
  classical
  simp [badSet]

theorem bad_bound [Fintype ι] [Module.Finite K R] (cross : Cross A) :
    (badSet A).card ≤ finrank K R := by
  classical
  have h (s : ↥(badSet A)) := distinguish cross ((bad_iff _).mp s.property)
  choose x f z n t using h
  have lin : LinearIndependent K x := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have e := congrArg (f i) hg
    rw [map_sum,map_zero,Finset.sum_eq_single i] at e
    · rw [map_smul] at e
      exact (smul_eq_zero.mp e).resolve_right (n i)
    · intro j _ hj
      rw [map_smul, t i j.val ((bad_iff _).mp j.property).size
        (fun eq => hj (Subtype.ext eq.symm)) _ (z j), smul_zero]
    · simp
  simpa using lin.fintype_card_le_finrank

variable {V : Type v} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem triple_count [Fintype ι] {B : ι → Subalgebra K (End K V)} (cross : Cross B) :
    (badSet B).card ≤ (finrank K V)^2 := by
  rw [pow_two,← finrank_linearMap K K V V]
  exact bad_bound cross

end Operators
end
end PSV

