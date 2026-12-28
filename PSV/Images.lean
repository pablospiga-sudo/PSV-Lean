module

public import PSV.TripleRank
public import PSV.Derived

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 320000
universe u v w z r₀
noncomputable section
namespace Operators
open Module
variable {K : Type u} [Field K] {R : Type r₀} [Ring R] [Algebra K R]
  {ι : Type w} {A : ι → Subalgebra K R}
variable {V : Type v} [AddCommGroup V] [Module K V]
  {B : ι → Subalgebra K (End K V)}

variable {G : Type z} [Group G]

lemma map_D (f : R →ₐ[K] End K V) {x : R} (h : x ∈ D (⊤ : Subalgebra K R)) :
    f x ∈ D f.range := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,_,a,_,b,_,r,_,rfl⟩ := hz
    simp only [map_mul,map_sub]
    exact D_right (D_left ⟨l,rfl⟩ (D_comm ⟨a,rfl⟩ ⟨b,rfl⟩)) ⟨r,rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact (D _).add_mem ha hb
  | smul a b _ hb => rw [map_smul]; exact (D _).smul_mem _ hb

def extendRep (f : G →* End K V) : MonoidAlgebra K G →ₐ[K] End K V :=
  MonoidAlgebra.lift K (End K V) G f

lemma extend_comm (f g : G →* End K V) (h : ∀ a b, Commute (f a) (g b))
    (x y : MonoidAlgebra K G) : Commute (extendRep f x) (extendRep g y) := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b => simpa only [extendRep, MonoidAlgebra.lift_of] using h a b
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | smul a b hb => rw [map_smul]; exact hb.smul_right a
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | smul a b hb => rw [map_smul]; exact hb.smul_left a

def images (f : ι → G →* End K V) (i : ι) := (extendRep (f i)).range

lemma cross_images {f : ι → G →* End K V}
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (f i a) (f j b)) : Cross (images f) := by
  rintro i j p _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact extend_comm _ _ (h p) x y

def rk (a : End K V) := finrank K (LinearMap.range a)

variable [Module.Finite K V]

lemma rank_add (a b : End K V) :
    rk (a+b) ≤
      rk a + rk b :=
  (Submodule.finrank_mono (LinearMap.range_add_le a b)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma list_bound [Fintype ι] (f : ι → R →ₐ[K] End K V)
    (v : Vanish fun i => (f i).range)
    (qs : List (Factor (D (⊤ : Subalgebra K R)))) :
    ∑ i, rk (f i (qs.map term).sum) ≤
      2 * qs.length * finrank K V := by
  induction qs with
  | nil => simp [rk]
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,map_add,List.length_cons]
    refine le_trans (Finset.sum_le_sum fun i _ => rank_add (f i (term q)) (f i (qs.map term).sum)) ?_
    rw [Finset.sum_add_distrib]
    have h : ∑ i, rk (f i (term q)) ≤ 2 * finrank K V := by
      simp only [term,map_mul]
      exact triple_rank v (fun i => map_D (f i) q.1.property)
        (fun i => map_D (f i) q.2.1.property) (fun i => map_D (f i) q.2.2.property)
    exact (Nat.add_le_add h ih).trans (by rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.add_comm])

theorem image_bound [Fintype ι] (f : ι → G →* End K V)
    (v : Vanish (images f)) (a : G)
    {qs : List (Factor (D (⊤ : Subalgebra K (MonoidAlgebra K G))))}
    (ha : MonoidAlgebra.of K G a - 1 = (qs.map term).sum) :
    ∑ i, rk (f i a - 1) ≤ 2 * qs.length * finrank K V := by
  have t := list_bound (fun i => extendRep (f i)) v qs
  rw [← ha] at t
  simpa only [extendRep,map_sub,MonoidAlgebra.lift_of,map_one] using t

end Operators
end
end PSV

