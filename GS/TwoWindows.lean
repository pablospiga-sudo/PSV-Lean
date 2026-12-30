module

public import GS.Tariff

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

variable (T : Term.{v} d h c)

lemma tier_cross (x : Node d) (e : i+j+1 ≤ T.r) :
    tier T x i ≤ centralizer (tier T x j : Set T.G) := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero =>
      intro g _
      rw [mem_centralizer_iff]
      intro z hz
      have : z = 1 := Subgroup.mem_bot.mp hz
      simp [this]
    | succ j =>
      rw [tier_eq T x (by omega : i ≤ T.r),tier_eq T x (by omega : j ≤ T.r)]
      exact T.D.cross (by omega) _ _

def dualFee (j m : ℕ) := fee T (j+3) (m-2) + fee T (j+3) (T.r-m-j-2)

lemma dual_pos (j m : ℕ) : 0 ≤ dualFee T j m := add_nonneg (fee_pos T _ _) (fee_pos T _ _)

lemma tier_normal (x : Node d) (i : ℕ) :
    stabilizer T.G x ≤ normalizer (tier T x (i+1) : Set T.G) :=
  (T.D.layer_norm (min_le_right i T.r)).2

lemma tier_ball (x : Node d) (b : i < T.r) :
    tier T x (i+1) ≤ ballKernel (tree d) T.A x 1 := by
  rw [tier_eq T x b.le]
  exact (T.D.layer_ball b.le).trans (ball_sub (by omega))

def depth (d : Degrees) (h M : ℕ) := constant (cap d) h * (1+M)

lemma cheap_comm {m M : ℕ} (a z : T.G) (x : Node d)
    (hd : ∀ b, 2 ≤ d b) (b : 2 ≤ m) (l : m+j+2 ≤ T.r)
    (u : a ∈ tier T x (m+j+1)) (v : z ∈ tier T x (T.r-m+1))
    (q : dualFee T j m ≤ M) :
    ⁅a,z⁆ ∈ ballKernel (tree d) T.A x (T.r-depth d h M) := by
  let B := ballKernel (tree d) T.A x 1
  have w : ⁅a,z⁆ ∈ ballKernel (tree d) T.A x 1 := by
    have e := tier_ball T x (by omega : m+j < T.r) u
    have f := tier_ball T x (by omega : T.r-m < T.r) v
    rw [commutatorElement_def]
    exact B.mul_mem (B.mul_mem (B.mul_mem e f) (B.inv_mem e)) (B.inv_mem f)
  have f := comm_class (tier_normal T x _) (tier_normal T x _) u v
    (tier_cross T x (by omega : m-2 + (T.r-m+1)+1 ≤ T.r))
    (tier_cross T x (by omega : T.r-m-j-2 + (m+j+1)+1 ≤ T.r))
  have g : cl (stabilizer T.G x) ⁅a,z⁆ ≤ 2^M := by
    apply f.trans
    apply from_lg
    rw [lg_mul (Nat.pos_of_ne_zero ri_ne) (Nat.pos_of_ne_zero ri_ne)]
    have q' := (add_le_add (fee_index T x (j+3) (m-2)) (fee_index T x (j+3) (T.r-m-j-2))).trans q
    rw [show m-2+(j+3) = m+j+1 by omega,
      show T.r-m-j-2+(j+3) = T.r-m+1 by omega] at q'
    exact q'
  have y := ((T.D.lemma_2_2 (T.full.branch hd) T.L (by omega) index_ne_zero T.idx x).2 (2^M)
    (Nat.one_le_pow _ _ (by decide))).1
  simp only [Nat.log_pow (by decide : 1 < 2)] at y
  exact y (Subgroup.subset_closure ⟨w,g⟩)

lemma dual_total {s k : ℕ} (b : s+j+2 ≤ k) (hd : ∀ b, 2 ≤ d b) (hr : 2 ≤ T.r) :
    ∑ i ∈ mid T.r k, dualFee T j (i+s) ≤ 4*((j+3:ℕ):ℝ)*constant (cap d) h*((T.r+1:ℕ):ℝ) := by
  unfold dualFee
  rw [Finset.sum_add_distrib]
  have u := fee_total T hd hr (j+3) k (fun i => i+s-2)
    (by intro a ha b hb;simp only [Finset.mem_coe,in_mid] at ha hb;dsimp;omega)
    (by intro i hi;rw [in_mid] at hi;omega)
  have v := fee_total T hd hr (j+3) k (fun i => T.r-(i+s)-j-2)
    (by intro a ha b hb;simp only [Finset.mem_coe,in_mid] at ha hb;dsimp;omega)
    (by intro i _;omega)
  exact (add_le_add u v).trans_eq (by ring)

end PathLaw
end
end GS
