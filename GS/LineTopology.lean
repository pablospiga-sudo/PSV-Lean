module

public import GS.UniformPath
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace PathLaw
open Series
variable {d : Degrees} {h i n j r : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c)
open MeasureTheory TopologicalSpace

instance lineMeas : MeasurableSpace (Line d) := borel _
instance lineBorel : BorelSpace (Line d) := ⟨rfl⟩

lemma coord (i : ℤ) : Continuous (fun l : Line d => l.val (some i)) :=
  (continuous_apply (some i)).comp continuous_subtypeVal
lemma aux_coord : Continuous (fun l : Line d => l.val none) :=
  (continuous_apply none).comp continuous_subtypeVal
instance metrizable : MetrizableSpace (Line d) := MetrizableSpace.subtype {l : Stream d | ValidLine l}

def bothDisks (d : Degrees) (k : ℕ) := disk (anchorAt d false) k ∪ disk (anchorAt d true) k
include S in
lemma finite_both (k : ℕ) : (bothDisks d k).Finite := (S.disk_fin _ _).union (S.disk_fin _ _)
lemma in_both (b : Bool) {x : Node d} {k} (m : x ∈ disk (anchorAt d b) k) : x ∈ bothDisks d k := by
  cases b
  · exact Or.inl m
  exact Or.inr m

include S in
theorem compact : CompactSpace (Line d) := by
  let C (i : Option ℤ) : Set (Pt (Node d)) := bothDisks d (i.elim 1 Int.natAbs)
  have t (i) : (C i).Finite := finite_both S _
  refine (isCompact_iff_compactSpace (s := {l : Stream d | ValidLine l})).mp ?_
  apply (isCompact_pi_infinite fun i => (t i).isCompact).of_isClosed_subset
  · refine IsClosed.inter (s₁ := {l : Stream d | Anchored d (l (some 0)) (l none)})
      (s₂ := {l : Stream d | Straight (d := d) (fun i => l (some i))}) ?_ ?_
    · have h : Continuous (fun l : Stream d => (l (some 0),l none)) :=
        (continuous_apply _).prodMk (continuous_apply _)
      exact (isClosed_discrete {p : Pt (Node d) × Pt (Node d) | Anchored d p.1 p.2}).preimage h
    have e : {l : Stream d | Straight (d := d) (fun i => l (some i))} =
        ⋂ i : ℤ, ⋂ j : ℤ, {l : Stream d | δ (l (some i)) (l (some j)) = (j-i).natAbs} := by
      ext l; simp only [Set.mem_iInter,Set.mem_ofPred_eq];rfl
    rw [e]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    let F (z : Pt (Node d) × Pt (Node d)) := δ z.1 z.2
    have b : Continuous (fun l : Stream d => (l (some i),l (some j))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact isClosed_eq ((continuous_of_discreteTopology (f := F)).comp b) continuous_const
  intro l hl i
  let p : Line d := ⟨l,hl⟩
  cases i with
  | none => exact in_both _ (k := 1) (dist_eq_one_iff_adj.mpr (slot p)).le
  | some i =>
    have v := site_root p i
    rw [site_zero] at v
    exact in_both _ (k := i.natAbs) v.le

def Agree (k : ℕ) (l m : Line d) := ticket l = ticket m ∧ ∀ i : ℤ, i.natAbs ≤ k → site l i = site m i

lemma close_near (k : ℕ) (l : Line d) : ∀ᶠ m in 𝓝 l, Agree k m l := by
  have b : ∀ᶠ m in 𝓝 l, ∀ i ∈ Set.Icc (-(k:ℤ)) k, site m i = site l i := by
    refine (eventually_all_finite (Set.finite_Icc _ _)).mpr fun i _ => ?_
    have a := (coord i (d:=d)).tendsto l
    rw [nhds_discrete (Pt (Node d))] at a
    exact tendsto_pure.mp a
  have a := (aux_coord (d:=d)).tendsto l
  rw [nhds_discrete (Pt (Node d))] at a
  exact ((tendsto_pure.mp a).and b).mono fun _ h => ⟨h.1,fun i hi => h.2 i ⟨by omega,by omega⟩⟩

theorem cylinder (k : ℕ) (l : Line d) : IsClopen {m | Agree k m l} := by
  constructor
  · refine IsClosed.inter (s₁ := {m : Line d | m.val none = l.val none})
      (s₂ := {m : Line d | ∀ i : ℤ, i.natAbs ≤ k → m.val (some i) = l.val (some i)})
      (isClosed_eq aux_coord continuous_const) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (coord i) continuous_const
  apply isOpen_iff_mem_nhds.mpr
  intro m hm
  exact (close_near k m).mono fun n hn => ⟨hn.1.trans hm.1,fun i hi => (hn.2 i hi).trans (hm.2 i hi)⟩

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
    exact fun e => h ⟨b.1.symm.trans (e.1.trans a.1),
      fun i hi => (b.2 i hi).symm.trans ((e.2 i hi).trans (a.2 i hi))⟩
  have cov : Set.univ ⊆ ⋃ k, U k := by
    rintro ⟨l,m⟩ _
    apply Set.mem_iUnion.mpr
    by_cases u : ticket l = ticket m
    swap
    · exact ⟨0,.inr fun e => u e.1⟩
    by_cases b : ∀ i, site l i = site m i
    · have h : l = m := line_ext u b
      subst m;exact ⟨0,.inl (by simpa using he)⟩
    push Not at b
    obtain ⟨i,u⟩ := b
    exact ⟨i.natAbs,.inr fun e => u (e.2 i le_rfl)⟩
  have dir : Monotone U := fun _ _ h _ a => a.imp_right fun n u => n ⟨u.1,fun i hi => u.2 i (hi.trans h)⟩
  obtain ⟨k,b⟩ := isCompact_univ.elim_directed_cover U op cov dir.directed_le
  exact ⟨k,fun l m e => ((b (Set.mem_univ (l,m))).resolve_right (not_not.mpr e)).le⟩

end PathLaw
end
end GS
