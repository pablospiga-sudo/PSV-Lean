module

public import GS.Projection

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
open Topology TopologicalSpace

variable {d : Degrees}

theorem generate {Y : Type v} [Group Y] [TopologicalSpace Y] (f : Y →* Equiv.Perm (Node d))
    (K : Subgroup Y) (o : Node d) (fin : (GS.Series.disk o 2).Finite)
    (adj : ∀ a ∈ K, PreservesPerm (tree d) (f a))
    (pres : ∀ a ∈ K, ∀ x, colour (f a x) = colour x)
    (tr : ∀ y, colour y = colour o → ∃ a ∈ K, f a o = y)
    (comp : ∀ y, IsCompact {a ∈ K | f a o = y}) :
    ∃ B : Set Y, IsCompact B ∧ Subgroup.closure B = K := by
  let J := GS.Series.disk o 2
  let B := ⋃ y ∈ J, {a ∈ K | f a o = y}
  have compact : IsCompact B := fin.isCompact_biUnion (fun y _ => comp y)
  let L := Subgroup.closure B
  have le : L ≤ K := by
    apply (Subgroup.closure_le _).mpr
    intro a m
    obtain ⟨_,_,u,_⟩ := Set.mem_iUnion₂.mp m
    exact u
  have base (a : Y) (m : a ∈ K) (j : f a o ∈ J) : a ∈ L :=
    Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨_,j,m,rfl⟩)
  let hit (x : Node d) := ∃ a ∈ L, f a o = x
  have two {x u z : Node d} (e : (tree d).Adj x u) (j : (tree d).Adj u z)
      (hx : hit x) : hit z := by
    obtain ⟨a,m,rfl⟩ := hx
    let y := (f a).symm z
    have py : colour y = colour o := by
      rw [← pres _ (le m) y,show f a y = z from (f a).apply_symm_apply _,flip j,flip e,
        Bool.not_not,pres _ (le m)]
    obtain ⟨b,hb,t⟩ := tr y py
    have k : f b o ∈ J := by
      rw [t]
      let v := (f a).symm u
      have l : (tree d).Adj o v := (adj a (le m) _ _).mpr (by
        rw [show f a v = u from (f a).apply_symm_apply _];exact e)
      have r : (tree d).Adj v y := (adj a (le m) _ _).mpr (by
        simp only [v,y,Equiv.apply_symm_apply];exact j)
      exact (biregular_tree d).connected.dist_triangle.trans
        (show (tree d).dist o v + (tree d).dist v y ≤ 2 by
          rw [dist_eq_one_iff_adj.mpr l,dist_eq_one_iff_adj.mpr r])
    exact ⟨a*b,mul_mem m (base b hb k),by rw [map_mul,Equiv.Perm.mul_apply,t]; exact (f a).apply_symm_apply _⟩
  have mv (y : Node d) : colour y = colour o → hit y := by
    have q := spread (biregular_tree d).connected
      (P := fun x => (colour x = colour o → hit x) ∧
        (colour x ≠ colour o → ∀ w, (tree d).Adj x w → hit w))
      (x := o) ⟨fun _ => ⟨1,one_mem _,by rw [map_one]; rfl⟩,fun h => (h rfl).elim⟩
      (fun x z e t => by
        constructor
        · exact fun h => t.2 (by rw [← h,flip e];simp) z e
        intro h w j
        exact two e j (t.1 (by
          rw [flip e] at h
          cases u : colour x <;> cases v : colour o <;> simp_all))) y
    exact q.1
  refine ⟨B,compact,le_antisymm le ?_⟩
  intro a m
  obtain ⟨b,k,e⟩ := mv (f a o) (pres _ m _)
  have t : f (b⁻¹*a) o = o := by
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← e]
    exact (f b).symm_apply_apply _
  have z := base _ (K.mul_mem (K.inv_mem (le k)) m) (by rw [t]; simp [J,GS.Series.disk])
  simpa using L.mul_mem k z

variable {h : ℕ} {c : PairCode d} (S : Series.{v} d h c)
namespace Series

lemma keeps {a : S.Pair} (m : a ∈ S.HH) (x : Node d) : colour (a.1 x) = colour x := by
  obtain ⟨g,r,_⟩ := m
  obtain ⟨i,u⟩ := (r.1 x).exists
  rw [← u]
  exact (S.term i).full.keep _ _

theorem compact_generation (o : Node d) :
    (∃ B : Set S.Pair, IsCompact B ∧ Subgroup.closure B = S.HH) ∧
    ∃ B : Set (Equiv.Perm (Node d)), IsCompact B ∧ Subgroup.closure B = S.H := by
  refine ⟨generate (MonoidHom.fst (Equiv.Perm (Node d)) (Equiv.Perm S.D)) S.HH o (S.disk_fin o 2)
    (fun _ m => (S.automorphism m).1) (fun _ m => S.keeps m) (S.trans o) (S.compact S.all o),?_⟩
  apply generate (MonoidHom.id _) S.H o (S.disk_fin o 2) _ _ _ (S.view_compact S.all o)
  · rintro _ ⟨a,m,rfl⟩
    exact (S.automorphism m).1
  · rintro _ ⟨a,m,rfl⟩
    exact S.keeps m
  intro y t
  obtain ⟨a,m,e⟩ := S.trans o y t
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
end GS
