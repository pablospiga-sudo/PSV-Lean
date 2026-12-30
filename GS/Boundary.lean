module

public import GS.LineMeasure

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
open Sample

lemma edges {B ε : ℝ} {k N : ℕ} (a : ℕ → ℝ) (r : 2*k ≤ N) (e : 0 ≤ ε)
    (b : ∀ i, |a i| ≤ B) (h : ∀ i, k ≤ i → i+k < N → |a i| ≤ ε) :
    |∑ i ∈ Finset.range N, a i| ≤ (N:ℝ)*ε + 2*k*B := by
  let f (i : ℕ) := |a i|
  have ini : ∑ i ∈ Finset.range k, f i ≤ k*B := by
    simpa using (Finset.sum_le_sum (s:=Finset.range k) (fun i _ => b i))
  have fin : ∑ i ∈ Finset.Ico (N-k) N, f i ≤ k*B := by
    simpa [Nat.sub_sub_self (by omega : k ≤ N)] using
      (Finset.sum_le_sum (s:=Finset.Ico (N-k) N) (fun i _ => b i))
  have mid : ∑ i ∈ Finset.Ico k (N-k), f i ≤ (N:ℝ)*ε := by
    refine (Finset.sum_le_sum (g:=fun _ => ε) (fun i hi => ?_)).trans ?_
    · obtain ⟨l,u⟩ := Finset.mem_Ico.mp hi
      exact h i l (by omega)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) e
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  change (∑ i ∈ Finset.range N, f i) ≤ _
  rw [← Finset.sum_range_add_sum_Ico f (Nat.sub_le N k),
    ← Finset.sum_range_add_sum_Ico f (by omega : k ≤ N-k)]
  linarith

lemma shift_total (a : ℕ → ℝ) (N k : ℕ) :
    ∑ i ∈ Finset.range N, (a (i+k)-a i) =
      (∑ i ∈ Finset.range k, a (N+i)) - ∑ i ∈ Finset.range k, a i := by
  have t := Finset.sum_range_add a k N
  rw [add_comm k N,Finset.sum_range_add] at t
  simp only [add_comm k] at t
  rw [Finset.sum_sub_distrib]
  linarith

lemma discrepancy {C ε : ℝ} {k N s : ℕ} (a b : ℕ → ℝ) (r : 2*k ≤ N) (ep : 0 ≤ ε)
    (ha : ∀ i, |a i| ≤ C) (hb : ∀ i, |b i| ≤ C)
    (h : ∀ i, k ≤ i → i+k < N → |a i - b (i+s)| ≤ ε) :
    |(∑ i ∈ Finset.range N, a i) - ∑ i ∈ Finset.range N, b i| ≤
      (N:ℝ)*ε + 2*k*(2*C) + s*(2*C) := by
  have e := edges (fun i => a i - b (i+s)) r ep (B:=2*C)
    (by intro i;exact (abs_sub _ _).trans (by linarith [ha i,hb (i+s)])) h
  have f : |∑ i ∈ Finset.range N, (b (i+s)-b i)| ≤ s*(2*C) := by
    rw [shift_total,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s:=Finset.range s) (f:=fun i => |b (N+i)-b i|)
      (g:=fun _ => 2*C) fun i _ => (abs_sub _ _).trans (by linarith [hb (N+i),hb i]))
  rw [Finset.sum_sub_distrib] at e f
  exact (abs_sub_le _ _ _).trans (add_le_add e f)

def Matching (τ : Line d → Line d) (s : ℕ) :=
  ∀ k, ∀ᶠ n in along, ∀ i : ℕ, k+1 ≤ i → i+(k+1) < (S.term n).r+1 →
    ∃ (hi : i ≤ (S.term n).r) (hj : i+s ≤ (S.term n).r)
      (e : Sample (S.term n) i ≃ Sample (S.term n) (i+s)),
      ∀ p, Agree k (τ (p.line S hi)) ((e p).line S hj)

lemma matched {τ : Line d → Line d} {s : ℕ} (M : Matching S τ s)
    (f : Line d → ℝ) (hf : Continuous f) {ε : ℝ} (ep : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ n in along, ∀ i : ℕ, k ≤ i → i+k < (S.term n).r+1 →
      |row S n (f ∘ τ) i - row S n f (i+s)| ≤ ε := by
  obtain ⟨k,u⟩ := modulus S hf ep
  refine ⟨k+1,(M k).mono fun n m i a b => ?_⟩
  obtain ⟨hi,hj,e,v⟩ := m i a b
  let _ := Sample.finite S _ hi
  let _ := Sample.finite S _ hj
  let _ := exists_sample (S.term n) S.pos (i := i) (by omega)
  rw [row_at S _ hi,row_at S _ hj,← reindex e]
  exact avg_error fun p => u _ _ (v p)
end PathLaw
end
end GS
