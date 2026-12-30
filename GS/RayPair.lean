module

public import GS.Splice
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

/-- Ambient product includes pairs having common initial edges. -/
abbrev Rays (d : Degrees) := ℤ → Pt (Node d)
instance ptMeas (X : Type u) : MeasurableSpace (Pt X) := borel _
instance ptBorel (X : Type u) : BorelSpace (Pt X) := ⟨rfl⟩

def halfTurn (l : Line d) (f : Node d → Node d) : Rays d :=
  fun i => @ite (Node d) (i ≤ 0) _ (site l i) (f (site l i))

def apart (p : Line d × Joint S) : Rays d :=
  halfTurn p.1 (fun x => S.rho p.2.val • x)

lemma track_cont : Continuous (track (d:=d)) := continuous_pi fun i => coord i

lemma apart_cont : Continuous (apart S) := by
  apply continuous_pi
  intro i
  by_cases e : i ≤ 0
  · have eq : (fun p => apart S p i) = (fun p : Line d × Joint S => track p.1 i) := by
      funext p
      rw [apart,halfTurn,ite_eq_left e];rfl
    rw [eq];exact (coord i).comp continuous_fst
  have eq : (fun p => apart S p i) = (fun p : Line d × Joint S => track (spin S (proj S p.2) p.1) i) := by
    funext p
    rw [apart,halfTurn,ite_eq_right e]
    exact (spin_site S (proj S p.2) p.1 i).symm
  rw [eq];exact (coord i).comp (turn S)

def Window (k : ℕ) (D : Set (Rays d)) :=
  ∀ x y, (∀ i : ℤ, i.natAbs ≤ k → x i = y i) → (x ∈ D ↔ y ∈ D)

lemma window_clopen {D : Set (Rays d)} (u : Window k D) : IsClopen D := by
  have b (x : Rays d) : ∀ᶠ y in 𝓝 x, x ∈ D ↔ y ∈ D := by
    have v : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Icc (-(k:ℤ)) k, y i = x i := by
      refine (eventually_all_finite (Set.finite_Icc _ _)).mpr fun i _ => ?_
      have a := (continuous_apply i (A:=fun _ => Pt (Node d))).tendsto x
      rw [nhds_discrete (Pt (Node d))] at a
      exact tendsto_pure.mp a
    exact v.mono fun y p => u x y fun i hi => (p i ⟨by omega,by omega⟩).symm
  exact ⟨isClosed_iff_frequently.mpr fun x e => by
    obtain ⟨_,m,h⟩ := (e.and_eventually (b x)).exists
    exact h.mpr m,
    isOpen_iff_mem_nhds.mpr fun x e => (b x).mono fun _ m => m.mp e⟩

lemma splice_read {T : Term.{v} d h c} (p : Sample T i) (hi : i < T.r)
    (g : RootGroup T) (s : Success p g) (m : k ≤ i) (v : i+k ≤ T.r) (j : ℤ) (hj : j.natAbs ≤ k) :
    track (p.line S hi.le) j =
      halfTurn ((splice p hi g s).line S hi.le) (fun x => g.val⁻¹ • x) j := by
  change site _ j = _
  rw [halfTurn,read S p hi.le j (by omega) (by omega),
    read S (splice p hi g s) hi.le j (by omega) (by omega)]
  dsimp only [splice]
  by_cases e : j ≤ 0
  · rw [ite_eq_left e,ite_eq_left (by omega : ((i:ℤ)+j).toNat ≤ i)]
  rw [ite_eq_right e,ite_eq_right (by omega : ¬((i:ℤ)+j).toNat ≤ i),inv_smul_smul]

end PathLaw
end
end GS
