module

public import GS.Witnesses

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

def shared (l t : ℕ) (u x : Node d) :=
  Many l fun z : S.D => hit S t u z ∧ hit S t x z

def failSet (l t k : ℕ) : Set (Line d) := {y | ¬shared S l t (site y 0) (site y k)}

lemma shared_test (u : Node d) (l t k : ℕ) :
    ∀ᶠ n in along, ∀ x ∈ disk u k,
      Many l (fun a => a ∈ S.front u t n ∧ a ∈ S.front x t n) → shared S l t u x := by
  let _ : Finite (S.keep (S.front u t)) := S.f_fin u t
  filter_upwards [S.keep_isos (S.front u t),(eventually_all_finite (S.disk_fin u k)).mpr
    (fun x _ => eventually_all.mpr fun a : S.F u t => S.membership (S.front x t) a.val)]
    with n f v
  obtain ⟨e,rep⟩ := f
  intro x b p
  apply p.map (fun z : S.D => S.rep z.val n)
  rintro a ⟨m,h⟩
  obtain ⟨z,r⟩ := e.surjective ⟨a,m⟩
  have eq : S.rep z.val n = a := (rep z).symm.trans (congrArg Subtype.val r)
  exact ⟨⟨z.val,S.F_D u t z.property⟩,⟨z.property,(v x b z).mpr (eq.symm ▸ h)⟩,eq⟩

lemma fail_clopen (l t k : ℕ) : IsClopen (failSet S l t k) :=
  by
    let V := {z : Pt (Node d) × Pt (Node d) | ¬shared S l t z.1 z.2}
    have p := (coord (d:=d) 0).prodMk (coord (d:=d) k)
    have h := (isClosed_discrete V).preimage p
    have u := (isOpen_discrete V).preimage p
    exact ⟨h,u⟩

lemma zero_bad {l M : ℕ} (hj : l^(rate (cap d)) ≤ j) (k : ℕ) :
    ∀ᶠ n in along, ∀ i ∈ mid (S.term n).r (k+j+2),
      dualFee (S.term n) j i ≤ M → dualFee (S.term n) j (i+k) ≤ M →
      row S n ((failSet S l (depth d h M) k).indicator 1) i = 0 := by
  filter_upwards [eventually_all.mpr (fun b : Bool => shared_test S (anchorAt d b) l (depth d h M) k),S.far (2*j+3)] with n r hr
  intro i hi u v
  rw [in_mid] at hi
  have m : i ≤ (S.term n).r := by omega
  let _ := Sample.finite S _ m
  let _ := exists_sample (S.term n) S.pos m
  rw [row_at S _ m,← avg_const (I:=Sample (S.term n) i) 0]
  congr 1;funext p
  apply Set.indicator_of_notMem
  intro e
  apply e
  have t := site_root (p.line S m) k
  rw [line_zero] at t
  change shared S l (depth d h M) (site (p.line S m) 0) (site (p.line S m) k)
  rw [line_zero]
  apply r (parity c.1 i) _ (t.le.trans (by simp))
  rw [read S p m k (by omega) (by omega),show ((i:ℤ)+k).toNat = i+k by omega]
  obtain ⟨f,inj,hf⟩ := same_elements p (valency S) S.prime m (M:=M) hj hr
  refine ⟨f,inj,fun b => ⟨?_,hf b (i+k) (by omega) (by omega) v⟩⟩
  have a := hf b i (by omega) (by omega) u
  rw [p.anchor] at a
  exact a

lemma ind_le {X : Type w} (E : Set X) (x : X) : E.indicator (1 : X → ℝ) x ≤ 1 := by
  by_cases e : x ∈ E <;> simp [e]

include L in
theorem paired_bound {l : ℕ} (hj : l^(rate (cap d)) ≤ j) (M k : ℕ) :
    M * (μ : Measure _).real (failSet S l (depth d h M) k) ≤ 8*((j+3:ℕ):ℝ)*constant (cap d) h := by
  have c := fail_clopen S l (depth d h M) k
  rw [← integral_indicator_one c.2.measurableSet]
  apply row_limit S L _ (c.continuous_indicator continuous_one) (ind_le _) (by positivity) (k+j+2)
  filter_upwards [zero_bad S (M:=M) hj k] with n a
  have hr : 2 ≤ (S.term n).r := by have := (S.big n).1;omega
  have b := add_le_add (dual_total (S.term n) (j:=j) (s:=0) (k:=k+j+2) (by omega) S.pos hr)
    (dual_total (S.term n) (j:=j) (s:=k) (k:=k+j+2) le_rfl S.pos hr)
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
end GS
