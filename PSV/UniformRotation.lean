module

public import PSV.LineMeasure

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
open Sample

variable {T : Term.{v} d h c}

lemma uniform_averages {I : Type u} {J : Type w} [Finite I] [Finite J] (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) :=
  (avg_pair (Function.uncurry f)).symm.trans (avg_swap _)

lemma uniform_rotation (hi : i ≤ T.r) [Finite (Sample T 0)] [Finite (Sample T i)]
    [Finite (stabilizer T.G (root d))]
    (a : Sample T 0 → Sample T i) (ha : ∀ p, ∃ g : T.G, ∀ j, (a p).path j = g • p.path j)
    (f : Sample T i → ℝ) :
    avg (fun p => avg (fun k : stabilizer T.G (root d) => f (rotate k (a p)))) = avg f := by
  let e := bring T hi
  have eq (p : Sample T 0) : ∃ t : stabilizer T.G (root d), a p = rotate t (e p) := by
    obtain ⟨g,G⟩ := ha p
    obtain ⟨b,B⟩ := brought p hi
    have H (j) : (g*b⁻¹) • (e p).path j = (a p).path j := by
      unfold e;rw [B,G,mul_smul,inv_smul_smul]
    have h := H i
    rw [(e p).anchor,(a p).anchor] at h
    exact ⟨⟨_,mem_stabilizer_iff.mpr h⟩,Sample.ext fun j _ => (H j).symm⟩
  have av (p : Sample T 0) :
      avg (fun k : stabilizer T.G (root d) => f (rotate k (a p))) =
        avg (fun k : stabilizer T.G (root d) => f (rotate k (e p))) := by
    obtain ⟨t,j⟩ := eq p
    rw [j,← reindex (Equiv.mulRight t) (fun k => f (rotate k (e p)))]
    congr 1;funext k
    exact congrArg f (Sample.ext fun j _ => (mul_smul k.val t.val ((e p).path j)).symm)
  simp_rw [av]
  rw [uniform_averages (fun p k => f (rotate k (e p)))]
  have turn (k : stabilizer T.G (root d)) :
      avg (fun p => f (rotate k (e p))) = avg f := reindex (e.trans (rotate k)) f
  simp_rw [turn,avg_const]

lemma position_law (n : ℕ) (u : i ≤ (S.term n).r)
    (a : Sample (S.term n) 0 → Sample (S.term n) i)
    (ha : ∀ p, ∃ g : (S.term n).G, ∀ j, (a p).path j = g • p.path j)
    (f : Line d → ℝ) :
    row S n f i = (let _ := (S.term n).D.fin (root d)
      avg (fun p => avg (fun k : stabilizer (S.term n).G (root d) =>
        f ((rotate k (a p)).line S u)))) := by
  let _ := Sample.finite S _ u
  let _ := (S.term n).D.fin (root d)
  rw [row_at S _ u]
  exact (uniform_rotation u a ha (fun p => f (p.line S u))).symm
end PathLaw
end
end PSV
