module

public import PSV.CommIdeal
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
noncomputable section
namespace Operators
open Module
open scoped commutatorElement
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]
  {ι : Type w} {A : ι → Subalgebra K R}

variable {G : Type z} [Group G]

def Absorbs (E : Submodule K R) := ∀ x ∈ E, ∀ y : R, x*y ∈ E

lemma Absorbs.prod {E : Submodule K R} (e : Absorbs E) (F : Submodule K R) :
    Absorbs (F * E) := by
  intro t ht y
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro a ha b hb; rw [mul_assoc]; exact Submodule.mul_mem_mul ha (e _ hb _)
  · intro a b ha hb; rw [add_mul]; exact (F * E).add_mem ha hb

def congruence (f : G →* R) {E : Submodule K R} (e : Absorbs E) : Subgroup G where
  carrier := {g | f g - 1 ∈ E}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change f (g*h) - 1 ∈ E
    rw [map_mul,show f g*f h-1 = (f g-1)*f h+(f h-1) by rw [sub_mul,one_mul]; abel]
    exact E.add_mem (e _ hg _) hh
  inv_mem' := by
    intro g hg
    change f g⁻¹ - 1 ∈ E
    have m := E.neg_mem (e _ hg (f g⁻¹))
    change -((f g - 1)*f g⁻¹) ∈ E at m
    rwa [sub_mul,one_mul,←map_mul,mul_inv_cancel,map_one,neg_sub] at m

lemma comm_congr (f : G →* R) {E : Submodule K R} (e : Absorbs E)
    {g h : G} (m : f g * f h - f h * f g ∈ E) : ⁅g,h⁆ ∈ congruence f e := by
  change f ⁅g,h⁆ - 1 ∈ E
  have t := e _ (e _ m (f g⁻¹)) (f h⁻¹)
  rw [sub_mul, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul] at t
  simpa only [commutatorElement_def,mul_inv_cancel_right,mul_inv_cancel,map_one] using t

lemma double_congr (f : G →* R) {E : Submodule K R} (e : Absorbs E)
    {H : Subgroup G} (m : H ≤ congruence f e) : ⁅H,H⁆ ≤ congruence f (e.prod E) := by
  refine commutator_le.mpr fun g hg h hh => comm_congr f _ ?_
  have x : f g - 1 ∈ E := m hg
  have y : f h - 1 ∈ E := m hh
  rw [show f g * f h - f h * f g =
    (f g - 1)*(f h - 1) - (f h - 1)*(f g - 1) by
      simp only [sub_mul,mul_sub,mul_one,one_mul]; abel]
  exact (E * E).sub_mem (Submodule.mul_mem_mul x y) (Submodule.mul_mem_mul y x)

theorem third_derived (f : G →* R) {g : G} (h : g ∈ Subgroup.derivedSeries G 3) :
    let E := D (⊤ : Subalgebra K R)
    f g - 1 ∈ E * E * E := by
  intro E
  have e : Absorbs E := fun _ hx _ => D_right hx (Algebra.mem_top)
  have a : Subgroup.derivedSeries G 1 ≤ congruence f e :=
    commutator_le.mpr fun _ _ _ _ => comm_congr f e (D_comm Algebra.mem_top Algebra.mem_top)
  have b := double_congr f e a
  have c : f g - 1 ∈ (E * E) * (E * E) := double_congr f (e.prod E) b h
  have d : E * E ≤ E := Submodule.mul_le.mpr fun x hx y _ => e x hx y
  exact (mul_le_mul_right d (E * E)) c

abbrev Factor (E : Submodule K R) := E × E × E

def term {E : Submodule K R} (q : Factor E) : R := q.1.val * q.2.1.val * q.2.2.val

lemma expand {E : Submodule K R} {x : R} (h : x ∈ E * E * E) :
    ∃ qs : List (Factor E), x = (qs.map term).sum := by
  refine Submodule.mul_induction_on h ?_ ?_
  · intro u hu v hv
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro a ha b hb
      exact ⟨[(⟨a,ha⟩,⟨b,hb⟩,⟨v,hv⟩)],by simp [term]⟩
    · intro a b ha hb
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      exact ⟨s ++ t,by rw [add_mul,hs,ht,List.map_append,List.sum_append]⟩
  · intro a b ha hb
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s ++ t,by rw [hs,ht,List.map_append,List.sum_append]⟩

end Operators
end
end PSV

