module

public import PSV.Cells

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [Clean G]

namespace LC
variable {T : Set (LC G)} {a b : LC G}
lemma fixes_tests (f : T.Finite) (h : ∀ a ∈ cells T, g • a = a) (m : b ∈ T) : g • b = b := by
  have aux {u : G} (p : ∀ a ∈ cells T, u • a = a) : b ≤ u • b := by
    rw [criterion]
    by_contra n
    obtain ⟨a,c,e⟩ := cells_hit f n
    have r : a ≤ b := (c.2.1 b m).resolve_right (fun k => e (eq_bot_iff.mpr
      ((inf_le_inf_left _ inf_le_right).trans_eq ((test _ _).mpr ((perp_le _ _).mpr k)))))
    have v := (move_le u _ _).mpr r
    rw [p _ c] at v
    exact e (eq_bot_iff.mpr ((inf_le_inf v inf_le_left).trans_eq inf_compl_eq_bot))
  have p := aux (u := g⁻¹) (fun a c => inv_smul_eq_iff.mpr (h a c).symm)
  exact le_antisymm (by simpa only [smul_inv_smul] using (move_le g _ _).mpr p) (aux h)

def FaithOn (U : Subgroup G) := ∀ g ∈ U, (∀ a : LC G, g • a = a) → g = 1

structure Partition (U V : Subgroup G) (P : Set (LC G)) : Prop where
  fin : P.Finite
  nonzero : ∀ a ∈ P, a ≠ ⊥
  sep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a ⊓ b = ⊥
  cover : ∀ z, z ≠ ⊥ → ∃ a ∈ P, a ⊓ z ≠ ⊥
  stable : ∀ g ∈ U, ∀ a ∈ P, g • a ∈ P
  detect : ∀ g ∈ U, (∀ a ∈ P, g • a = a) → g ∈ V

theorem partition (c : CO U) (faith : FaithOn U) (o : IsOpen (W : Set G)) :
    ∃ P, Partition U W P := by
  classical
  have k : IsCompact ((U : Set G) \ (W : Set G)) := c.1.inter_right o.isClosed_compl
  let M (a : LC G) := (stabilizer G a : Set G)ᶜ
  have op (a : LC G) : IsOpen (M a) :=
    ((stabilizer G a).isClosed_of_isOpen a.open_fix).isOpen_compl
  have r : (U : Set G) \ (W : Set G) ⊆ ⋃ a, M a := by
    intro g m
    by_contra h
    have e := faith g m.1 fun a => mem_stabilizer_iff.mp
      (by_contra fun t => h (Set.mem_iUnion.mpr ⟨a,t⟩))
    exact m.2 (e ▸ W.one_mem)
  obtain ⟨F,u⟩ := k.elim_finite_subcover M op r
  let T := ⋃ a ∈ F, (fun g => g • a) '' (U : Set G)
  have f : T.Finite := F.finite_toSet.biUnion fun a _ => finite_moves c a
  have s (g : G) (hg : g ∈ U) : ∀ a ∈ T, g • a ∈ T := by
    intro a m
    obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp m
    exact Set.mem_iUnion₂.mpr ⟨b,hb,g*x,mul_mem hg hx,mul_smul _ _ _⟩
  refine ⟨cells T,cells_finite f,fun _ m => m.1,
    fun _ m _ n h => by_contra fun z => h (cell_unique m n z),
    fun _ => cells_hit f,fun _ m _ n => cells_move s m n,?_⟩
  intro g hg h
  by_contra n
  obtain ⟨a,m,p⟩ := Set.mem_iUnion₂.mp (u ⟨hg,n⟩)
  exact p (mem_stabilizer_iff.mpr (fixes_tests f h (Set.mem_iUnion₂.mpr
    ⟨a,m,1,U.one_mem,one_smul _ _⟩)))

lemma Partition.smaller {P : Set (LC G)} (p : Partition U W P)
    (u : g ∈ U) (k : Supported g b) (h : a ∈ P) (m : g • a ≠ a) : a < b := by
  have e := p.sep a h _ (p.stable g u _ h) (Ne.symm m)
  have l : a ⊓ bᶜ ≤ g • a := (k _ inf_le_right).symm.le.trans
    ((move_le _ _ _).mpr inf_le_left)
  have r : a ⊓ bᶜ = ⊥ := eq_bot_iff.mpr ((le_inf inf_le_left l).trans_eq e)
  exact lt_of_le_of_ne ((criterion _ _).mpr ((inf_comm _ _).trans r))
    (fun h => m (h.symm ▸ k.fixed))

lemma Partition.found {P : Set (LC G)} (p : Partition U W P)
    (u : g ∈ U) (k : Supported g b) (n : g ∉ W) : ∃ a ∈ P, a < b := by
  by_contra! h
  exact n (p.detect g u fun a m => by_contra fun ne => h a m (p.smaller u k m ne))

end LC
end
end PSV

