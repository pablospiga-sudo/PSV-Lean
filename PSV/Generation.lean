module

public import PSV.Projection

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
open Topology TopologicalSpace

variable {d : ℕ}

theorem generate {Y : Type v} [Group Y] [TopologicalSpace Y] (f : Y →* Equiv.Perm (Node d))
    (K : Subgroup Y) (o : Node d) (fin : ((tree d).neighborSet o).Finite)
    (adj : ∀ a ∈ K, PreservesPerm (tree d) (f a))
    (tr : ∀ y, ∃ a ∈ K, f a o = y)
    (comp : ∀ y, IsCompact {a ∈ K | f a o = y}) :
    ∃ B : Set Y, IsCompact B ∧ Subgroup.closure B = K := by
  let J := insert o ((tree d).neighborSet o)
  let B := ⋃ y ∈ J, {a ∈ K | f a o = y}
  have compact : IsCompact B := (fin.insert o).isCompact_biUnion (fun y _ => comp y)
  let L := Subgroup.closure B
  have le : L ≤ K := by
    apply (Subgroup.closure_le _).mpr
    intro a m
    obtain ⟨_,_,u,_⟩ := Set.mem_iUnion₂.mp m
    exact u
  have base (a : Y) (m : a ∈ K) (j : f a o ∈ J) : a ∈ L :=
    Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨_,j,m,rfl⟩)
  have mv (y : Node d) : ∃ a ∈ L, f a o = y := by
    refine spread (regular_tree d).connected (P := fun x => ∃ a ∈ L, f a o = x)
      (x := o) ⟨1,one_mem _,by rw [map_one]; rfl⟩ ?_ y
    rintro u w e ⟨a,m,rfl⟩
    obtain ⟨b,hb,t⟩ := tr ((f a).symm w)
    have k : f b o ∈ J := by
      rw [t]
      apply Set.mem_insert_of_mem
      exact (adj a (le m) _ _).mpr (by rw [Equiv.apply_symm_apply]; exact e)
    exact ⟨a*b,mul_mem m (base b hb k),by rw [map_mul,Equiv.Perm.mul_apply,t,Equiv.apply_symm_apply]⟩
  refine ⟨B,compact,le_antisymm le ?_⟩
  intro a m
  obtain ⟨b,k,e⟩ := mv (f a o)
  have t : f (b⁻¹*a) o = o := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← e]
    exact (f b).symm_apply_apply _
  have z := base _ (K.mul_mem (K.inv_mem (le k)) m) (by rw [t]; exact Set.mem_insert _ _)
  simpa using L.mul_mem k z

variable {h : ℕ} {c : PairCode d} (S : Series.{v} d h c)
namespace Series

theorem compact_generation (o : Node d) :
    (∃ B : Set S.Pair, IsCompact B ∧ Subgroup.closure B = S.HH) ∧
    ∃ B : Set (Equiv.Perm (Node d)), IsCompact B ∧ Subgroup.closure B = S.H := by
  refine ⟨generate (MonoidHom.fst (Equiv.Perm (Node d)) (Equiv.Perm S.D)) S.HH o (S.star_finite o)
    (fun _ m => (S.automorphism m).1) (S.trans o) (S.compact S.all o),?_⟩
  apply generate (MonoidHom.id _) S.H o (S.star_finite o) _ _ (S.view_compact S.all o)
  · rintro _ ⟨a,m,rfl⟩
    exact (S.automorphism m).1
  intro y
  obtain ⟨a,m,e⟩ := S.trans o y
  exact ⟨_,⟨a,m,rfl⟩,e⟩

theorem topology :
    IsTopologicalGroup S.HH ∧ IsTopologicalGroup S.H ∧
    SecondCountableTopology S.HH ∧ SecondCountableTopology S.H ∧
    T2Space S.HH ∧ T2Space S.H :=
  by
    let _ := pointCount (X := Node d)
    let _ := pointCount (X := ↥S.D)
    have i : SecondCountableTopology S.Pair := inferInstance
    exact ⟨inferInstance,inferInstance,IsEmbedding.subtypeVal.secondCountableTopology,
      IsEmbedding.subtypeVal.secondCountableTopology,inferInstance,inferInstance⟩

end Series
end
end PSV
