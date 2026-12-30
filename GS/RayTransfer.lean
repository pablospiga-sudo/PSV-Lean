module

public import GS.RayAverage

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

def trialTurn {T : Term.{v} d h c} (l : Line d) (g : RootGroup T) :=
  halfTurn l (fun x => g.val • x)

lemma turn_test {D : Set (Rays d)} (u : Window k D) :
    ∀ᶠ n in along, ∀ l : Line d, rotated S D l =
      (let _ := (S.term n).D.fin (root d)
       avg fun g : RootGroup (S.term n) => D.indicator (1 : Rays d → ℝ) (trialTurn l g)) := by
  filter_upwards [ball_images S k] with n b
  let T := S.term n
  let _ := T.D.fin o
  have t (g : RootGroup T) : ∃ a : Joint S, ∀ x ∈ bothDisks d k, S.rho a.val • x = g.val • x := by
    obtain ⟨a,p⟩ := b.le (Set.mem_range_self g)
    exact ⟨a,fun x h => congrFun p ⟨x,h⟩⟩
  choose v h using t
  intro l
  let f (g : RootGroup T) := D.indicator (1 : Rays d → ℝ) (trialTurn l g)
  apply haar_avg S v (spinTest S D l)
    ((spinTest_cont S u).comp (continuous_const.prodMk continuous_id'))
  intro a
  obtain ⟨g,p⟩ := b.ge (Set.mem_range_self a)
  change _ = avg f
  rw [← reindex (Equiv.mulRight g) f]
  congr 1;funext r
  have eq : apart S (l,v r*a) ∈ D ↔ trialTurn l (r*g) ∈ D := by
    apply u
    intro i hi
    rw [apart,trialTurn,halfTurn,halfTurn]
    dsimp only [Subgroup.coe_mul]
    split
    · rfl
    have e : g.val • site l i = S.rho a.val • site l i :=
      congrFun p ⟨site l i,in_both (kind l) (by change δ (anchorAt d (kind l)) _ ≤ k;rw [← site_zero,site_root]; exact hi)⟩
    rw [map_mul,mul_smul,mul_smul,← e,h r]
    apply in_both (kind l)
    change δ (anchorAt d (kind l)) _ ≤ k
    rw [← site_zero]
    have w := (S.term n).D.dist g.val (site l 0) (site l i)
    rw [show g.val • site l 0 = site l 0 from by rw [site_zero];exact end_fixed g.property _,site_root] at w
    exact w.le.trans hi
  change D.indicator (1 : Rays d → ℝ) _ = D.indicator (1 : Rays d → ℝ) (trialTurn l (r*g))
  by_cases e : trialTurn l (r*g) ∈ D
  · rw [Set.indicator_of_mem e,Set.indicator_of_mem (eq.mpr e)];rfl
  rw [Set.indicator_of_notMem e,Set.indicator_of_notMem (mt eq.mp e)]

lemma limited_rotation {D : Set (Rays d)} (u : Window k D) :
    ∀ᶠ n in along, ∀ i ∈ mid (S.term n).r (k+1), row S n (baseTest D) i ≤
      Nat.card (Codes (S.term n) i) * row S n (rotated S D) i := by
  filter_upwards [turn_test S u] with n t
  intro i hi
  rw [in_mid] at hi
  have h : i < (S.term n).r := by omega
  let _ := (S.term n).D.fin o
  let _ := Sample.finite S _ h.le
  let f (p : Sample (S.term n) i) := track (p.line S h.le)
  let g (z : Sample (S.term n) i × RootGroup (S.term n)) := trialTurn (z.1.line S h.le) z.2
  rw [row_at S _ h.le,row_at S _ h.le]
  simp_rw [t]
  apply average_count D f g
  apply splice_count (valency S) h
  intro p m r s
  exact (u _ _ (splice_read S p h r s (k:=k) (by omega) (by omega))).mp m

end PathLaw
end
end GS
