module

public import PSV.Means

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

lemma parent_word {x y : Node d} (e : (tree d).Adj x y) (l : δ o y = δ o x + 1) :
    y.val.tail = x.val := by
  rw [root_length,root_length] at l
  obtain ⟨a,h|h⟩ := e
  · simp [h]
  rw [h,List.length_cons] at l;omega

lemma fixed_parent (g : S.H) {x y : Node d} (h : g • o = o) (f : g • y = y)
    (e : (tree d).Adj x y) (b : δ o y = δ o x + 1) : g • x = x := by
  let t : tree d ≃g tree d := ⟨MulAction.toPerm g,fun {_ _} => (S.H_act g _ _).symm⟩
  have v : δ (g • o) (g • x) = δ o x := t.dist_eq o x
  rw [h] at v
  have a := (S.H_act g _ _).mp e
  rw [f] at a
  exact Subtype.ext ((parent_word a (by rw [v,b])).symm.trans (parent_word e b))

lemma endpoints (l : Line d) (n : ℕ) :
    band S l 0 0 n = S.upstairsK (site l n) ⊓ Joint S := by
  induction n with
  | zero => rw [Nat.cast_zero,band_single,width_zero,site_zero];exact (inf_idem _).symm
  | succ n ih =>
    rw [Nat.cast_succ,band_next S l _ _ _ (by omega),width_zero,ih]
    refine le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right)) ?_
    rintro g ⟨x,y⟩
    refine ⟨x,?_,y⟩
    change S.rho g ∈ S.K _
    apply mem_stabilizer_iff.mpr
    apply fixed_parent S _ (mem_stabilizer_iff.mp (show S.rho g ∈ S.K o from y))
      (mem_stabilizer_iff.mp (show S.rho g ∈ S.K (site l ((n:ℤ)+1)) from x))
    · rw [← dist_eq_one_iff_adj,site_dist];simp
    rw [site_root,site_root];omega

lemma base_subdegree (x : Node d) :
    (S.upstairsK x).relIndex (Joint S) = subdeg S.H o x := by
  unfold upstairsK Joint
  rw [relIndex_comap,Subgroup.map_comap_eq_self_of_surjective S.rho_surj]
  rfl

lemma exact_meter (n : ℕ) : unrestricted S 0 n = meter S n := by
  funext l
  unfold unrestricted runCost toll
  rw [endpoints,inf_relIndex_right,base_subdegree];rfl

include L in
theorem rate_lower : 1 / slope d ≤ beta S μ 0 := by
  apply ge_of_tendsto (finite_chain S L 0)
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [exact_meter]
  have v : 0 < (n:ℝ) := by exact_mod_cast p
  exact le_trans (by rw [← mul_div_assoc,inv_mul_cancel₀ v.ne'])
    (mul_le_mul_of_nonneg_left (L.positive n) (by positivity))

include L in
lemma positive_rate : 0 < beta S μ 0 :=
  (one_div_pos.mpr (slope_pos S)).trans_le (rate_lower S L)

end PathLaw
end
end PSV
