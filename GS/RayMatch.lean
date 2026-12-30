module

public import GS.Domination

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

lemma rot_open (z w : S.D) : IsOpen {a : S.HH | S.rot a z = w} :=
  (point_open z w).preimage (continuous_snd.comp continuous_subtypeVal)

def solutions (x : Rays d) : Set (Joint S) :=
  {a | ∀ z, z ∈ tailSet S x 1 ↔ S.rot a.val z ∈ tailSet S x (-1)}

lemma ray_meas (ε : ℤ) (z : S.D) :
    MeasurableSet {x : Rays d | z ∈ tailSet S x ε} :=
  tail_meas S (v:=fun x : Rays d => x) (fun i t a =>
    ((isOpen_discrete {y : Pt (Node d) | hit S t y a}).preimage
      (continuous_apply i (A:=fun _ : ℤ => Pt (Node d)))).measurableSet) ε z

lemma match_meas : MeasurableSet {p : Rays d × Joint S | p.2 ∈ solutions S p.1} := by
  apply mall
  intro z
  apply MeasurableSet.iff ((ray_meas S 1 z).preimage measurable_fst)
  have f : {p : Rays d × Joint S | S.rot p.2.val z ∈ tailSet S p.1 (-1)} =
      {p : Rays d × Joint S | ∃ w : S.D, S.rot p.2.val z = w ∧ w ∈ tailSet S p.1 (-1)} := by
    ext;simp
  rw [f]
  apply mex
  intro w
  rw [Set.ofPred_and]
  exact ((rot_open S z w).preimage (continuous_subtypeVal.comp continuous_snd)).measurableSet.inter
    ((ray_meas S (-1) w).preimage measurable_fst)

lemma left_half (l : Line d) (a : Joint S) (z : S.D) :
    z ∈ tailSet S (apart S (l,a)) (-1) ↔ z ∈ tail S l (-1) := by
  have e (i : ℤ) (p : 0 ≤ i) : apart S (l,a) (-1*i) = site l (-1*i) := by
    rw [apart,halfTurn,ite_eq_left (by omega : -1*i ≤ 0)]
  constructor <;> rintro ⟨t,h⟩ <;> refine ⟨t,fun b => ?_⟩ <;>
    obtain ⟨i,m,v⟩ := h (max 0 b) <;> refine ⟨i,by omega,?_⟩
  · rw [e i (by omega)] at v;exact v
  rw [e i (by omega)];exact v

lemma right_half (l : Line d) (a : Joint S) (z : S.D) :
    S.rot a.val z ∈ tailSet S (apart S (l,a)) 1 ↔ z ∈ tail S l 1 := by
  have e (i : ℤ) (p : 1 ≤ i) : apart S (l,a) (1*i) = S.rho a.val • site l (1*i) := by
    rw [apart,halfTurn,ite_eq_right (by omega : ¬1*i ≤ 0)]
  constructor <;> rintro ⟨t,h⟩ <;> refine ⟨t,fun b => ?_⟩ <;>
    obtain ⟨i,m,v⟩ := h (max 1 b) <;> refine ⟨i,by omega,?_⟩
  · rw [e i (by omega),hit_rot] at v;exact v
  rw [e i (by omega),hit_rot];exact v

lemma match_shift (l : Line d) (a : Joint S) :
    solutions S (apart S (l,a)) = (fun b => b*a) ⁻¹' solutions S (track l) := by
  ext b
  change (∀ z, z ∈ tailSet S (apart S (l,a)) 1 ↔ _) ↔ _
  rw [(S.rot a.val).surjective.forall]
  simp only [right_half,left_half]
  rfl

end PathLaw
end
end GS
