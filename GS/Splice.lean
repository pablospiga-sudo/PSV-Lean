module

public import GS.RayCode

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

variable {T : Term.{v} d h c}
def splice (p : Sample T i) (hi : i < T.r) (g : RootGroup T) (s : Success p g) :
    Sample T i where
  tag := p.tag
  valid := p.valid
  path j := if j ≤ i then p.path j else g.val • p.path j
  anchor := by simp [p.anchor]
  adj j h := by
    by_cases b : j < i
    · rw [ite_eq_left b.le,ite_eq_left (Nat.succ_le_of_lt b)];exact p.adj j h
    have e : (if j ≤ i then p.path j else g.val • p.path j) = g.val • p.path j := by
      split
      · have : j = i := by omega
        rw [this,p.anchor,end_fixed g.property (parity c.1 i)]
      rfl
    rw [e,ite_eq_right (by omega : ¬ j+1 ≤ i)]
    exact (T.D.act g.val _ _).mp (p.adj j h)
  stop j h := by rw [ite_eq_right (by omega : ¬ j ≤ i),ite_eq_right hi.not_ge,p.stop j h]
  crit := by rw [ite_eq_left (Nat.zero_le _),ite_eq_right hi.not_ge];exact s

lemma undoSplice {p q : Sample T i} {hi : i < T.r} {g : RootGroup T}
    {s : Success p g} {u : Success q g} (e : splice p hi g s = splice q hi g u) : p = q := by
  have et := congrArg (fun r : Sample T i => r.tag) e
  refine Sample.ext et fun j _ => ?_
  have h := congrArg (fun r : Sample T i => r.path j) e
  dsimp only [splice] at h
  split at h
  · exact h
  exact MulAction.injective g.val h

lemma splice_count (hd : ∀ b, 2 ≤ d b) (hi : i < T.r)
    [Finite (Sample T i)] [Finite (RootGroup T)] (D : Set (Sample T i))
    (E : Set (Sample T i × RootGroup T))
    (u : ∀ p ∈ D, ∀ g, ∀ s : Success p g, (splice p hi g s,g⁻¹) ∈ E) :
    Nat.card D * Nat.card (RootGroup T) ≤ Nat.card (Codes T i) * Nat.card E := by
  classical
  choose f hf using fun p : D => ray_code p.val hd hi.le (by omega)
  let a (p : D) (g : RootGroup T) := Function.invFun (f p) (f p g)
  let r (p : D) (g : RootGroup T) := (a p g)⁻¹*g
  have h (p : D) (g : RootGroup T) : Success p.val (r p g) :=
    hf p _ g (Function.invFun_eq ⟨g,rfl⟩)
  let F (z : D × RootGroup T) : Codes T i × E :=
    (f z.1 z.2,⟨_,u z.1.val z.1.property (r z.1 z.2) (h z.1 z.2)⟩)
  rw [← Nat.card_prod,← Nat.card_prod]
  apply Nat.card_le_card_of_injective F
  rintro ⟨p,g⟩ ⟨q,b⟩ e
  have v : f p g = f q b := congrArg Prod.fst e
  have eq : (splice p.val hi (r p g) (h p g),(r p g)⁻¹) =
      (splice q.val hi (r q b) (h q b),(r q b)⁻¹) := congrArg (fun z => z.2.val) e
  have m := inv_injective (congrArg Prod.snd eq)
  have w := congrArg Prod.fst eq
  dsimp only at m w
  have t : p = q := by
    apply Subtype.ext
    have swap {k j : RootGroup T} (e : k = j) (x : Success p.val k) (y : Success q.val j)
        (l : splice p.val hi k x = splice q.val hi j y) : p.val = q.val := by
      subst j;exact undoSplice l
    exact swap m _ _ w
  subst q
  unfold r a at m
  rw [v] at m
  rw [mul_left_cancel m]

end PathLaw
end
end GS
