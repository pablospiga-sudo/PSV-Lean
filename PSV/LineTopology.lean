module

public import PSV.UniformPath
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace

instance lineMeas : MeasurableSpace (Line d) := borel _
instance lineBorel : BorelSpace (Line d) := ⟨rfl⟩

lemma coord (i : ℤ) : Continuous (fun l : Line d => l.val i) :=
  (continuous_apply i).comp continuous_subtypeVal

instance metrizable : MetrizableSpace (Line d) :=
  MetrizableSpace.subtype {l : ℤ → Pt (Node d) | l 0 = (root d : Node d) ∧ Straight l}

include S in
theorem compact : CompactSpace (Line d) := by
  let C (i : ℤ) : Set (Pt (Node d)) := disk (root d) i.natAbs
  have t (i : ℤ) : (C i).Finite := S.disk_fin _ _
  refine (isCompact_iff_compactSpace (s := {l : ℤ → Pt (Node d) | l 0 = (root d : Node d) ∧ Straight l})).mp ?_
  apply (isCompact_pi_infinite fun i => (t i).isCompact).of_isClosed_subset
  · refine IsClosed.inter (s₁ := {l : ℤ → Pt (Node d) | l 0 = (root d : Node d)})
      (s₂ := {l : ℤ → Pt (Node d) | Straight l}) ?_ ?_
    · exact isClosed_eq (continuous_apply 0) continuous_const
    have e : {l : ℤ → Pt (Node d) | Straight l} =
        ⋂ i : ℤ, ⋂ j : ℤ, {l : ℤ → Pt (Node d) | δ (l i) (l j) = (j-i).natAbs} := by
      ext l; simp only [Set.mem_iInter,Set.mem_ofPred_eq];rfl
    rw [e]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    let F (z : Pt (Node d) × Pt (Node d)) := δ z.1 z.2
    have b : Continuous (fun l : ℤ → Pt (Node d) => (l i,l j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact isClosed_eq ((continuous_of_discreteTopology (f := F)).comp b) continuous_const
  intro l hl i
  exact (site_root (⟨l,hl⟩ : Line d) i).le

def Agree (k : ℕ) (l m : Line d) := ∀ i : ℤ, i.natAbs ≤ k → site l i = site m i

lemma close_near (k : ℕ) (l : Line d) : ∀ᶠ m in 𝓝 l, Agree k m l := by
  have b : ∀ᶠ m in 𝓝 l, ∀ i ∈ Set.Icc (-(k:ℤ)) k, m.val i = l.val i := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).mpr fun i _ => ?_
    have a := (coord i (d:=d)).tendsto l
    rw [nhds_discrete (Pt (Node d))] at a
    exact tendsto_pure.mp a
  exact b.mono fun m h i hi => h i ⟨by omega,by omega⟩

theorem cylinder (k : ℕ) (l : Line d) : IsClopen {m | Agree k m l} := by
  constructor
  · show IsClosed {m : Line d | ∀ i : ℤ, i.natAbs ≤ k → m.val i = l.val i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (coord i) continuous_const
  apply isOpen_iff_mem_nhds.mpr
  intro m hm
  exact (close_near k m).mono fun n hn i hi => (hn i hi).trans (hm i hi)

include S in
lemma modulus {f : Line d → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ k, ∀ l m : Line d, Agree k l m → |f l - f m| ≤ ε := by
  let _ := compact S
  let U (k : ℕ) := {z : Line d × Line d | |f z.1 - f z.2| < ε ∨ ¬ Agree k z.1 z.2}
  have op (k) : IsOpen (U k) := by
    unfold U;rw [Set.ofPred_or]
    apply IsOpen.union
    · exact isOpen_lt ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs continuous_const
    apply isOpen_iff_mem_nhds.mpr
    intro z h
    filter_upwards [(continuous_fst.tendsto z).eventually (close_near k z.1),
      (continuous_snd.tendsto z).eventually (close_near k z.2)] with w b a
    exact fun e => h fun i hi => (b i hi).symm.trans ((e i hi).trans (a i hi))
  have cov : Set.univ ⊆ ⋃ k, U k := by
    rintro ⟨l,m⟩ _
    apply Set.mem_iUnion.mpr
    by_cases b : ∀ i, site l i = site m i
    · have h : l = m := Subtype.ext (funext b)
      subst m;exact ⟨0,.inl (by simpa using he)⟩
    push Not at b
    obtain ⟨i,u⟩ := b
    exact ⟨i.natAbs,.inr fun e => u (e i le_rfl)⟩
  have dir : Monotone U := fun _ _ h _ a => a.imp_right fun n u => n fun i hi => u i (hi.trans h)
  obtain ⟨k,b⟩ := isCompact_univ.elim_directed_cover U op cov dir.directed_le
  exact ⟨k,fun l m e => ((b (Set.mem_univ (l,m))).resolve_right (not_not.mpr e)).le⟩

end PathLaw
end
end PSV
