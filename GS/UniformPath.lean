module
public import GS.PathSpace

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

include S in
lemma valency : ∀ b, 2 ≤ d b := S.pos

include S in
lemma positive_anchor : 0 < d false := by have := S.pos false; omega

def Flip {G : Type u} [Group G] [MulAction G (Node d)] (R : Bool → Node d → Node d → G) :=
  ∀ b y t, (tree d).Adj (anchorAt d b) y → (tree d).Adj (anchorAt d (!b)) t →
    R b y t • anchorAt d b = t ∧ R b y t • y = anchorAt d (!b)

lemma exists_flip_of {G : Type u} [Group G] [MulAction G (Node d)]
    (p : Preserves (tree d) G) (pos : 0 < d false)
    (tr : ∀ x y : Node d, colour y = colour x → ∃ g : G, g • x = y)
    (st : ∀ x, StarTransitiveAt (tree d) (⊤ : Subgroup G) x) :
    ∃ R : Bool → Node d → Node d → G, Flip R := by
  classical
  have t (b : Bool) (y z : Node d) : ∃ g : G,
      (tree d).Adj (anchorAt d b) y → (tree d).Adj (anchorAt d (!b)) z →
        g • anchorAt d b = z ∧ g • y = anchorAt d (!b) := by
    by_cases h : (tree d).Adj (anchorAt d b) y ∧ (tree d).Adj (anchorAt d (!b)) z
    · have ty : colour z = colour (anchorAt d b) := by rw [flip h.2,anchor_eq pos,anchor_eq pos];simp
      obtain ⟨g,e⟩ := tr _ _ ty
      have m := (p g _ _).mp h.1
      rw [e] at m
      obtain ⟨a,_,s,u⟩ := st _ _ _ m h.2.symm
      exact ⟨a*g,fun _ _ => ⟨by rw [mul_smul,e,s],by rw [mul_smul,u]⟩⟩
    exact ⟨1,fun j k => (h ⟨j,k⟩).elim⟩
  exact ⟨fun b y z => (t b y z).choose,fun b y z => (t b y z).choose_spec⟩

namespace Sample
variable {T : Term.{v} d h c}

def rotate (k : stabilizer T.G (here d c i)) : Sample T i ≃ Sample T i where
  toFun p := p.move k.val (by rw [p.anchor];exact mem_stabilizer_iff.mp k.property) p.tag p.valid
  invFun q := q.move k.val⁻¹ (by rw [q.anchor];exact mem_stabilizer_iff.mp ((stabilizer T.G (here d c i)).inv_mem k.property)) q.tag q.valid
  left_inv p := ext rfl fun j _ => inv_smul_smul k.val (p.path j)
  right_inv q := ext rfl fun j _ => smul_inv_smul k.val (q.path j)

lemma next (p : Sample T i) (hi : i < T.r) : (tree d).Adj (here d c i) (p.path (i+1)) :=
  p.anchor ▸ p.adj i hi
lemma prev (q : Sample T (i+1)) (hi : i < T.r) : (tree d).Adj (here d c (i+1)) (q.path i) :=
  q.anchor ▸ (q.adj i hi).symm

lemma even (i : ℕ) : here d c (i+1+1) = here d c i := by simp [here,parity]

def advance (hi : i < T.r) {R : Bool → Node d → Node d → T.G} (r : Flip R) :
    Sample T i ≃ Sample T (i+1) where
  toFun p := p.move (R (parity c.1 i) (p.path (i+1)) p.tag)
    (r _ _ _ (p.next hi) p.valid).2 (p.path (i+1)) (by rw [even]; exact p.next hi)
  invFun q := q.move (R (parity c.1 i) q.tag (q.path i))⁻¹
    (inv_smul_eq_iff.mpr (r _ _ _ (by change (tree d).Adj (here d c i) q.tag;rw [← even (c:=c) i];exact q.valid) (q.prev hi)).1.symm)
    (q.path i) (q.prev hi)
  left_inv p := by
    let a := R (parity c.1 i) (p.path (i+1)) p.tag
    have e : a • p.path i = p.tag := by rw [p.anchor]; exact (r _ _ _ (p.next hi) p.valid).1
    refine ext e fun j _ => ?_
    change (R (parity c.1 i) (p.path (i+1)) (a • p.path i))⁻¹ • (a • p.path j) = _
    rw [e];exact inv_smul_smul a _
  right_inv q := by
    let a := R (parity c.1 i) q.tag (q.path i)
    have l : (tree d).Adj (here d c i) q.tag := by rw [← even (c:=c) i];exact q.valid
    have e : a⁻¹ • q.path (i+1) = q.tag := by
      rw [q.anchor,inv_smul_eq_iff];exact (r _ _ _ l (q.prev hi)).2.symm
    refine ext e fun j _ => ?_
    change R (parity c.1 i) (a⁻¹ • q.path (i+1)) (q.path i) • (a⁻¹ • q.path j) = _
    rw [e];exact smul_inv_smul a _

lemma term_positive (T : Term.{v} d h c) : 0 < d false := by
  obtain ⟨u,e⟩ := T.D.near T.L (root d)
  exact (T.full.pair (root d)).neighbour e

lemma exists_flip (T : Term.{v} d h c) : ∃ R : Bool → Node d → Node d → T.G, Flip R :=
  exists_flip_of T.D.act (term_positive T) (fun _ _ t => T.full.move t) T.D.star

lemma based (T : Term.{v} d h c) (hi : i ≤ T.r) :
    ∃ e : Sample T 0 ≃ Sample T i, ∀ p, ∃ g : T.G, ∀ j, (e p).path j = g • p.path j := by
  induction i with
  | zero => exact ⟨Equiv.refl _,fun _ => ⟨1,fun _ => (one_smul _ _).symm⟩⟩
  | succ i ih =>
    obtain ⟨R,a⟩ := exists_flip T
    obtain ⟨e,u⟩ := ih (by omega)
    refine ⟨e.trans (advance hi a),fun p => ?_⟩
    obtain ⟨g,hg⟩ := u p
    refine ⟨R (parity c.1 i) ((e p).path (i+1)) (e p).tag*g,fun j => ?_⟩
    rw [mul_smul,← hg]; rfl

def bring (T : Term.{v} d h c) (hi : i ≤ T.r) := (based T hi).choose
lemma brought (p : Sample T 0) (hi : i ≤ T.r) :
    ∃ g : T.G, ∀ j, (bring T hi p).path j = g • p.path j := (based T hi).choose_spec p

def line (p : Sample T i) (hi : i ≤ T.r) := (p.extendible S.pos hi).choose
lemma line_ticket (p : Sample T i) (hi : i ≤ T.r) : ticket (p.line S hi) = p.tag :=
  (p.extendible S.pos hi).choose_spec.1
lemma read (p : Sample T i) (hi : i ≤ T.r) (j : ℤ) (b : 0 ≤ i+j) (w : i+j ≤ (T.r:ℤ)) :
    site (p.line S hi) j = p.path (i+j).toNat := by
  have f := (p.extendible S.pos hi).choose_spec.2 (i+j).toNat (by omega)
  rw [show (((i+j).toNat:ℤ)-i) = j by omega] at f
  exact f
lemma line_zero (p : Sample T i) (hi : i ≤ T.r) : site (p.line S hi) 0 = here d c i := by
  simp [read S p hi 0 (by omega) (by omega),p.anchor]
lemma line_kind (p : Sample T i) (hi : i ≤ T.r) : kind (p.line S hi) = parity c.1 i := by
  rw [kind,line_zero,here,anchor_eq (positive_anchor S)]
end Sample
end PathLaw
end
end GS
