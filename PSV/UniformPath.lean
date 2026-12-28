module

public import PSV.PathSpace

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

include S in
lemma valency : 2 ≤ d := by have := S.prime.two_le; have := c.2.2.isLt; omega

def Flip {G : Type u} [Group G] [MulAction G (Node d)] (R : Node d → G) :=
  ∀ y, (tree d).Adj o y → R y • o = y ∧ R y • y = o

namespace Sample
variable {T : Term.{v} d h c}

def rotate (k : stabilizer T.G (root d)) : Sample T i ≃ Sample T i where
  toFun p := p.move k.val (by rw [p.anchor];exact mem_stabilizer_iff.mp k.property)
  invFun q := q.move k.val⁻¹ (by rw [q.anchor];exact mem_stabilizer_iff.mp ((stabilizer T.G (root d)).inv_mem k.property))
  left_inv p := ext fun j _ => inv_smul_smul k.val (p.path j)
  right_inv q := ext fun j _ => smul_inv_smul k.val (q.path j)

lemma next (p : Sample T i) (hi : i < T.r) : (tree d).Adj o (p.path (i+1)) :=
  p.anchor ▸ p.adj i hi
lemma prev (q : Sample T (i+1)) (hi : i < T.r) : (tree d).Adj o (q.path i) :=
  q.anchor ▸ (q.adj i hi).symm

def advance (hi : i < T.r) {R : Node d → T.G} (r : Flip R) :
    Sample T i ≃ Sample T (i+1) where
  toFun p := p.move (R (p.path (i+1))) (r _ (p.next hi)).2
  invFun q := q.move (R (q.path i))⁻¹ (inv_smul_eq_iff.mpr (r _ (q.prev hi)).1.symm)
  left_inv p := by
    refine ext fun j _ => ?_
    change (R (R (p.path (i+1)) • p.path i))⁻¹ • (R (p.path (i+1)) • p.path j) = _
    rw [p.anchor,(r _ (p.next hi)).1,inv_smul_smul]
  right_inv q := by
    refine ext fun j _ => ?_
    change R ((R (q.path i))⁻¹ • q.path (i+1)) • ((R (q.path i))⁻¹ • q.path j) = _
    rw [q.anchor,inv_smul_eq_iff.mpr (r _ (q.prev hi)).2.symm,smul_inv_smul]

lemma exists_flip (T : Term.{v} d h c) : ∃ R : Node d → T.G, Flip R := by
  classical
  have t (y : Node d) : ∃ g : T.G, (tree d).Adj o y → g • o = y ∧ g • y = o := by
    by_cases h : (tree d).Adj o y
    · obtain ⟨g,b⟩ := T.D.arc_move h h.symm
      exact ⟨g,fun _ => b⟩
    exact ⟨1,fun e => (h e).elim⟩
  exact ⟨fun y => (t y).choose,fun y => (t y).choose_spec⟩

lemma based (T : Term.{v} d h c) (hi : i ≤ T.r) :
    ∃ e : Sample T 0 ≃ Sample T i, ∀ p, ∃ g : T.G, ∀ j, (e p).path j = g • p.path j := by
  induction i with
  | zero => exact ⟨Equiv.refl _,fun _ => ⟨1,fun _ => (one_smul _ _).symm⟩⟩
  | succ i ih =>
    obtain ⟨R,a⟩ := exists_flip T
    obtain ⟨e,u⟩ := ih (by omega)
    refine ⟨e.trans (advance hi a),fun p => ?_⟩
    obtain ⟨g,hg⟩ := u p
    refine ⟨R ((e p).path (i+1))*g,fun j => ?_⟩
    rw [mul_smul,← hg]; rfl

def bring (T : Term.{v} d h c) (hi : i ≤ T.r) := (based T hi).choose
lemma brought (p : Sample T 0) (hi : i ≤ T.r) :
    ∃ g : T.G, ∀ j, (bring T hi p).path j = g • p.path j := (based T hi).choose_spec p

def line (p : Sample T i) (hi : i ≤ T.r) := (p.extendible (valency S) hi).choose
lemma read (p : Sample T i) (hi : i ≤ T.r) (j : ℤ) (b : 0 ≤ i+j) (w : i+j ≤ (T.r:ℤ)) :
    site (p.line S hi) j = p.path (i+j).toNat := by
  have f := (p.extendible (valency S) hi).choose_spec (i+j).toNat (by omega)
  rw [show (((i+j).toNat:ℤ)-i) = j by omega] at f
  exact f
end Sample
end PathLaw
end
end PSV
