module

public import PSV.Witnesses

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

def shared (l t : ℕ) (x : Node d) :=
  Many l fun z : S.D => hit S t o z ∧ hit S t x z

def failSet (l t k : ℕ) : Set (Line d) := {y | ¬shared S l t (site y k)}

lemma shared_test (l t k : ℕ) :
    ∀ᶠ n in along, ∀ x ∈ disk o k,
      Many l (fun a => a ∈ S.front o t n ∧ a ∈ S.front x t n) → shared S l t x := by
  let _ : Finite (S.keep (S.front o t)) := S.f_fin o t
  filter_upwards [S.keep_isos (S.front o t),(eventually_all_finite (S.disk_fin o k)).mpr
    (fun x _ => eventually_all.mpr fun a : S.F o t => S.membership (S.front x t) a.val)]
    with n f v
  obtain ⟨e,u⟩ := f
  intro x b p
  apply p.map (fun z : S.D => S.rep z.val n)
  rintro a ⟨m,h⟩
  obtain ⟨z,r⟩ := e.surjective ⟨a,m⟩
  have eq : S.rep z.val n = a := (u z).symm.trans (congrArg Subtype.val r)
  exact ⟨⟨z.val,S.F_D o t z.property⟩,⟨z.property,(v x b z).mpr (eq.symm ▸ h)⟩,eq⟩

lemma fail_clopen (l t k : ℕ) : IsClopen (failSet S l t k) :=
  ⟨(isClosed_discrete {x : Pt (Node d) | ¬shared S l t x}).preimage (coord k),
    (isOpen_discrete {x : Pt (Node d) | ¬shared S l t x}).preimage (coord k)⟩

lemma zero_bad {l M : ℕ} (hj : l^(2*(d-1)) ≤ j) (k : ℕ) :
    ∀ᶠ n in along, ∀ i ∈ mid (S.term n).r (k+j+1),
      dualFee (S.term n) j i ≤ M → dualFee (S.term n) j (i+k) ≤ M →
      row S n ((failSet S l (depth d h M) k).indicator 1) i = 0 := by
  filter_upwards [shared_test S l (depth d h M) k,S.far (2*j+2)] with n r hr
  intro i hi u v
  rw [in_mid] at hi
  have m : i ≤ (S.term n).r := by omega
  let _ := Sample.finite S _ m
  let _ := exists_sample (S.term n) (by omega) S.prime i
  rw [row_at S _ m,← avg_const (I:=Sample (S.term n) i) 0]
  congr 1;funext p
  apply Set.indicator_of_notMem
  intro e
  apply e
  apply r _ (by simp [disk,site_root])
  rw [read S p m k (by omega) (by omega),show ((i:ℤ)+k).toNat = i+k by omega]
  obtain ⟨f,inj,hf⟩ := same_elements p (valency S) S.prime m (M:=M) hj hr
  refine ⟨f,inj,fun b => ⟨?_,hf b (i+k) (by omega) (by omega) v⟩⟩
  have a := hf b i (by omega) (by omega) u
  rw [p.anchor] at a
  exact a

lemma ind_le {X : Type w} (E : Set X) (x : X) : E.indicator (1 : X → ℝ) x ≤ 1 := by
  by_cases e : x ∈ E <;> simp [e]

include L in
theorem paired_bound {l : ℕ} (hj : l^(2*(d-1)) ≤ j) (M k : ℕ) :
    M * (μ : Measure _).real (failSet S l (depth d h M) k) ≤ 4*((j+2:ℕ):ℝ)*constant d h := by
  have c := fail_clopen S l (depth d h M) k
  rw [← integral_indicator_one c.2.measurableSet]
  apply row_limit S L _ (c.continuous_indicator continuous_one) (ind_le _) (by positivity) (k+j+1)
  filter_upwards [zero_bad S (M:=M) hj k] with n a
  have hr : 1 ≤ (S.term n).r := by have := (S.big n).1;omega
  have b := add_le_add (dual_total (S.term n) (j:=j) (s:=0) (k:=k+j+1) (by omega) hr)
    (dual_total (S.term n) (j:=j) (s:=k) (k:=k+j+1) le_rfl hr)
  rw [← Finset.sum_add_distrib] at b
  refine le_trans (Finset.sum_le_sum ?_) (b.trans_eq (by ring))
  intro i hi
  rw [add_zero]
  have p := dual_pos (S.term n) j i
  have q := dual_pos (S.term n) j (i+k)
  by_cases e : dualFee (S.term n) j i ≤ M ∧ dualFee (S.term n) j (i+k) ≤ M
  · rw [a i hi e.1 e.2,mul_zero];exact add_nonneg p q
  exact (mul_le_of_le_one_right (Nat.cast_nonneg M) (row_le S _ (ind_le _) n i)).trans
    (by push Not at e; by_cases u : dualFee (S.term n) j i ≤ M
        · exact (e u).le.trans (le_add_of_nonneg_left p)
        · exact (not_le.mp u).le.trans (le_add_of_nonneg_right q))

end PathLaw
end
end PSV
