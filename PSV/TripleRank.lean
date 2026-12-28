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
variable {V : Type v} [AddCommGroup V] [Module K V]
  {B : ι → Subalgebra K (End K V)}

def singles (B : ι → Subalgebra K (End K V)) : Set V :=
  {z | ∃ i, ∃ d ∈ D (B i), ∃ x, z = d x}

def pairs (B : ι → Subalgebra K (End K V)) : Set V :=
  {z | ∃ i j, i ≠ j ∧ ∃ d ∈ D (B i), ∃ e ∈ D (B j), ∃ x, z = (d*e) x}

lemma kills_pair (van : Vanish B) {i j k : ι} (p : i ≠ j) (q : i ≠ k) (r : j ≠ k)
    {a b c : End K V} (ha : a ∈ D (B i)) (hb : b ∈ D (B j)) (hc : c ∈ D (B k))
    (x : V) : a ((b*c) x) = 0 := by
  have e := (vanish_iff _ _ _).mp (van p q r) a ha b hb c hc
  rw [← mul_apply_eq_comp, ← mul_assoc, e,LinearMap.zero_apply]

lemma shift_pair {i : ι} {b : End K V} (hb : b ∈ D (B i))
    {z : V} (hz : z ∈ pairs B) : b z ∈ pairs B := by
  obtain ⟨j,k,r,d,hd,e,he,x,rfl⟩ := hz
  by_cases h : i = j
  · subst i
    exact ⟨j,k,r,b*d,D_left (D_mem hb) hd,e,he,x,by simp only [mul_assoc,mul_apply_eq_comp]⟩
  · exact ⟨i,j,h,b,hb,d,hd,e x,rfl⟩

lemma act_span {X : Set V} {U : Submodule K V} {a : End K V}
    (m : ∀ z ∈ X, a z ∈ U) {z : V} (h : z ∈ Submodule.span K X) : a z ∈ U :=
  (show Submodule.span K X ≤ U.comap a from Submodule.span_le.mpr m) h

/- Use a basis of the pair space and extend it using single-index images.
Only the new vectors which survive modulo the pair space need a separate column. -/
open Classical in
def col (Y : Set V) (b c : ι → End K V) (i : ι) (z : V) : V :=
  if z ∈ Y then c i z else
    if b i z ∈ Submodule.span K Y then 0 else c i (b i z)

lemma col_span {X Y : Set V} (yx : Y ⊆ X) (yp : Y ⊆ pairs B)
    (py : pairs B ⊆ Submodule.span K Y) (sx : singles B ⊆ Submodule.span K X)
    {a b : ι → End K V} (c : ι → End K V) (i : ι)
    (ha : a i ∈ D (B i)) (hb : b i ∈ D (B i)) :
    LinearMap.range (c i * b i * a i) ≤ Submodule.span K (col Y b c i '' X) := by
  classical
  have aux {w : V} (h : w ∈ Submodule.span K Y) :
      c i w ∈ Submodule.span K (col Y b c i '' X) :=
    act_span (X := Y) (a := c i) (U := Submodule.span K (col Y b c i '' X)) (fun z hz => Submodule.subset_span
      ⟨z,yx hz,by simp [col,hz]⟩) h
  rintro _ ⟨x,rfl⟩
  rw [mul_apply_eq_comp]
  refine act_span (a := c i * b i) ?_ (sx ⟨i,a i,ha,x,rfl⟩)
  intro z hz
  rw [mul_apply_eq_comp]
  by_cases u : b i z ∈ Submodule.span K Y
  · exact aux u
  · have v : z ∉ Y := fun v => u (py (shift_pair hb (yp v)))
    exact Submodule.subset_span ⟨z,hz,by simp [col,u,v]⟩

open Classical in
lemma col_count [Fintype ι] (van : Vanish B) {Y : Set V} (yp : Y ⊆ pairs B)
    (py : pairs B ⊆ Submodule.span K Y)
    {b c : ι → End K V} (hb : ∀ i, b i ∈ D (B i)) (hc : ∀ i, c i ∈ D (B i))
    {z : V} (hz : z ∈ Y ∪ singles B) :
    (Finset.univ.filter fun i => col Y b c i z ≠ 0).card ≤ 2 := by
  by_cases u : z ∈ Y
  · obtain ⟨j,k,r,d,hd,e,he,x,hx⟩ := yp u
    refine le_trans (Finset.card_le_card (t := {j,k}) ?_) Finset.card_le_two
    intro i hi
    by_contra l
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at l
    apply (Finset.mem_filter.mp hi).2
    rw [col,ite_eq_left u,hx]
    exact kills_pair van l.1 l.2 r (hc i) hd he x
  · obtain ⟨j,d,hd,x,hx⟩ := hz.resolve_left u
    refine le_trans (Finset.card_le_card (t := {j}) ?_) (by simp)
    intro i hi
    rw [Finset.mem_singleton]
    by_contra l
    apply (Finset.mem_filter.mp hi).2
    have e : b i z ∈ pairs B := ⟨i,j,l,b i,hb i,d,hd,x,by rw [hx,mul_apply_eq_comp]⟩
    rw [col,ite_eq_right u,ite_eq_left (show b i z ∈ Submodule.span K Y from py e)]


open Classical in
lemma sparse_rank {X : Set V} [Fintype X] (g : V → V) (a : End K V)
    (h : LinearMap.range a ≤ Submodule.span K (g '' X)) :
    finrank K (LinearMap.range a) ≤ (Finset.univ.filter fun z : X => g z ≠ 0).card := by
  let T := Finset.univ.filter fun z : X => g z ≠ 0
  let S := T.image fun z : X => g z
  have v : LinearMap.range a ≤ Submodule.span K (S : Set V) := by
    refine h.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    by_cases hz' : g z = 0
    · rw [hz']; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_image.mpr
        ⟨⟨z,hz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz'⟩,rfl⟩)
  refine (Submodule.finrank_mono v).trans ((finrank_span_le_card (S : Set V)).trans ?_)
  rw [Finset.toFinset_coe]
  exact Finset.card_image_le

theorem triple_rank [Module.Finite K V] [Fintype ι] (van : Vanish B)
    {a b c : ι → End K V} (ha : ∀ i, a i ∈ D (B i)) (hb : ∀ i, b i ∈ D (B i))
    (hc : ∀ i, c i ∈ D (B i)) :
    ∑ i, finrank K (LinearMap.range (a i * b i * c i)) ≤ 2 * finrank K V := by
  classical
  obtain ⟨Y,yp,ye,yi⟩ := exists_linearIndependent K (pairs B)
  have py : pairs B ⊆ Submodule.span K Y := by rw [ye]; exact Submodule.subset_span
  obtain ⟨X,xs,yx,sx,xi⟩ := exists_linearIndepOn_id_extension
    (show LinearIndepOn K id Y from yi) (Set.subset_union_left (t := singles B))
  have ix : LinearIndependent K ((↑) : X → V) := xi
  let _ := ix.finite
  let _ := Fintype.ofFinite X
  calc
    _ ≤ ∑ i, ∑ z : X, if col Y b a i z ≠ 0 then 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.card_filter]
      exact sparse_rank _ _ (col_span yx yp py (fun _ hz => sx (Or.inr hz)) a i (hc i) (hb i))
    _ = ∑ z : X, ∑ i, if col Y b a i z ≠ 0 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _ : X, 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.card_filter]
      exact col_count van yp py hb ha (xs z.property)
    _ = 2 * Fintype.card X := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ix.fintype_card_le_finrank

end Operators
end
end PSV

