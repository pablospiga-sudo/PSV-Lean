module

public import GS.TwoWindows
public import GS.RowLimit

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

def Many {X : Type w} (l : ℕ) (p : X → Prop) : Prop :=
  ∃ f : Fin l → X, Function.Injective f ∧ ∀ b, p (f b)

lemma Many.map {X : Type w} {Y : Type z} {l : ℕ} {p : X → Prop} {q : Y → Prop}
    (m : Many l p)
    (f : Y → X) (r : ∀ a, p a → ∃ b, q b ∧ f b = a) : Many l q := by
  obtain ⟨g,i,t⟩ := m
  choose v u w using fun j => r (g j) (t j)
  exact ⟨v,fun j k h => i ((w j).symm.trans ((congrArg f h).trans (w k))),u⟩

variable {T : Term.{v} d h c}
lemma path_dist (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) {a b : ℕ} (u : a ≤ b) (v : b ≤ T.r) :
    δ (p.path a) (p.path b) = b-a := by
  obtain ⟨l,_,w⟩ := p.extendible hd hi
  rw [← w a (u.trans v),← w b v,site_dist];omega

lemma same_elements (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (hp : c.2.2.val.Prime) (hi : i ≤ T.r)
    {l M : ℕ} (hj : l^(rate (cap d)) ≤ j) (hr : 2*j+3 ≤ T.r) :
    Many l (fun g : T.G => ∀ m : ℕ, 2 ≤ m → m+j+2 ≤ T.r → dualFee T j m ≤ M →
      g ∈ ballKernel (tree d) T.A (p.path m) (T.r-depth d h M)) := by
  let _ : Fact c.2.2.val.Prime := ⟨hp⟩
  obtain ⟨y,e,_,arc,z,w,ns⟩ := T.D.critical_mover p.crit (by omega)
  let A := Layer (tree d) T.A c.2.2.val T.r (p.path 0) j
  let C := {b : T.G // ∃ g ∈ A, g*z*g⁻¹ = b}
  have bound : j < (Nat.card C)^(rate (cap d)) := by
    have r := T.D.movement (T.full.branch hd) T.L (by omega) T.P hr e (arc w) ns
    rw [cl_is_class] at r
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le j).trans r)
  have f : l < Nat.card C := lt_of_not_ge (fun u => bound.not_ge
    ((Nat.pow_le_pow_left u _).trans hj))
  let _ : Finite C := (Nat.card_pos_iff.mp ((Nat.zero_le _).trans_lt f)).2
  let F := (Fin.castLEEmb f.le).trans (Finite.equivFin C).symm.toEmbedding
  refine ⟨fun b => (F b).val * z⁻¹, fun b c h =>
    F.injective (Subtype.ext (mul_right_cancel h)),?_⟩
  intro b m u v q
  obtain ⟨a,t,g⟩ := (F b).property
  dsimp only
  rw [← g,← commutatorElement_def]
  apply cheap_comm T a z _ hd u v _ _ q
  · rw [tier_eq T _ (by omega : m+j ≤ T.r)]
    apply T.D.layers_from _ t
    rw [dist_comm,path_dist p hd hi (Nat.zero_le _) (by omega)];omega
  · rw [tier_eq T _ (Nat.sub_le _ _)]
    apply T.D.layers_from _ w
    rw [path_dist p hd hi (by omega) le_rfl];omega

end PathLaw
end
end GS
