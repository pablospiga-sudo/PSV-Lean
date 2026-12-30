module
public import GS.ExtendPath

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

/-- The extra coordinate at none is a neighbour of the *opposite* anchor.
Its uniform multiplicity compensates for unequal vertex stabilisers. -/
def Anchored (d : Degrees) (x ticket : Node d) :=
  x = anchorAt d (colour x) ∧ (tree d).Adj (anchorAt d (!(colour x))) ticket
abbrev Stream (d : Degrees) := Option ℤ → Pt (Node d)
def ValidLine (l : Stream d) :=
  Anchored d (l (some 0)) (l none) ∧ Straight (d := d) (fun i => l (some i))
abbrev Line (d : Degrees) := {l : Stream d // ValidLine l}
def site (l : Line d) (k : ℤ) : Node d := l.val (some k)
def ticket (l : Line d) : Node d := l.val none
def kind (l : Line d) := colour (site l 0)
def track (l : Line d) : ℤ → Pt (Node d) := fun i => l.val (some i)
lemma site_zero (l : Line d) : site l 0 = anchorAt d (kind l) := l.property.1.1
lemma slot (l : Line d) : (tree d).Adj (anchorAt d (!(kind l))) (ticket l) := l.property.1.2
lemma site_dist (l : Line d) (i j : ℤ) : δ (site l i) (site l j) = (j-i).natAbs := l.property.2 i j
lemma site_root (l : Line d) (i : ℤ) : δ (site l 0) (site l i) = i.natAbs := by
  simpa only [sub_zero] using site_dist l 0 i
lemma site_adj (l : Line d) (i : ℤ) (e : i.natAbs = 1) :
    (tree d).Adj (anchorAt d (kind l)) (site l i) := by
  rw [← site_zero]
  exact dist_eq_one_iff_adj.mp ((site_root l i).trans e)

def assemble (p : ℤ → Node d) (t : Node d) (r : Anchored d (p 0) t) (u : Straight p) :
    Line d := ⟨fun i => i.elim t p,r,u⟩

lemma line_ext {l m : Line d} (a : ticket l = ticket m) (b : ∀ i, site l i = site m i) : l = m := by
  apply Subtype.ext;funext i
  cases i with
  | none => exact a
  | some i => exact b i

abbrev here (d : Degrees) (c : PairCode d) (i : ℕ) := anchorAt d (parity c.1 i)

structure Sample (T : Term.{v} d h c) (i : ℕ) where
  path : ℕ → Node d
  tag : Node d
  anchor : path i = here d c i
  valid : (tree d).Adj (here d c (i+1)) tag
  adj : ∀ j < T.r, (tree d).Adj (path j) (path (j+1))
  stop : ∀ j ≥ T.r, path j = path T.r
  crit : Critical (tree d) T.A c.2.2.val T.r (path 0) (path T.r)

namespace Sample
variable {T : Term.{v} d h c}
lemma ext {p q : Sample T i} (t : p.tag = q.tag) (l : ∀ j ≤ T.r, p.path j = q.path j) : p = q := by
  have e : p.path = q.path := by
    funext j
    rcases le_total j T.r with u|u
    · exact l _ u
    rw [p.stop _ u,q.stop _ u,l _ le_rfl]
  cases p; cases q;congr

lemma move_crit (g : T.G) {x y : Node d}
    (m : Critical (tree d) T.A c.2.2.val T.r x y) :
    Critical (tree d) T.A c.2.2.val T.r (g • x) (g • y) := by
  refine ⟨(T.D.dist _ _ _).trans m.1,fun u => m.2 ?_⟩
  intro b h
  exact (T.D.ball_conj g b x 1).mp (u (T.D.layer_push g _ _ _ y (cj_in g h)))


def move (p : Sample T i) (g : T.G) (b : g • p.path j = here d c j)
    (t : Node d) (v : (tree d).Adj (here d c (j+1)) t) : Sample T j where
  path k := g • p.path k
  tag := t
  anchor := b
  valid := v
  adj k h := (T.D.act g _ _).mp (p.adj _ h)
  stop k h := by rw [p.stop _ h]
  crit := move_crit g p.crit

lemma exists_sample (T : Term.{v} d h c) (hd : ∀ b, 2 ≤ d b) (hi : i ≤ T.r) :
    Nonempty (Sample T i) := by
  have p : 0 < d false := by have := hd false;omega
  obtain ⟨x,y,hx,tx,_⟩ := T.critical
  obtain ⟨w,_,e⟩ := (biregular_tree d).connected.exists_path_of_dist x y
  have f := e.trans hx.1
  have col (j : ℕ) (u : j ≤ T.r) : colour (w.getVert j) = parity c.1 j := by
    induction j with
    | zero => rw [w.getVert_zero,tx,parity]
    | succ j ih =>
      rw [flip (w.adj_getVert_succ (by omega : j < w.length)),ih (by omega),parity]
  obtain ⟨g,b⟩ := T.full.move (a := w.getVert i) (b := here d c i)
    ((anchor_eq p _).trans (col i hi).symm)
  refine ⟨⟨fun k => g • w.getVert k,here d c i,b,(anchor_edge p (parity c.1 i)).symm,
    fun k h => (T.D.act g _ _).mp (w.adj_getVert_succ (by omega)),?_,?_⟩⟩
  · intro k h
    rw [w.getVert_of_length_le (by omega : w.length ≤ k),w.getVert_of_length_le f.le]
  rw [w.getVert_zero,w.getVert_of_length_le f.le]
  exact move_crit g hx

lemma extendible (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (m : i ≤ T.r) :
    ∃ l : Line d, ticket l = p.tag ∧ ∀ j ≤ T.r, site l ((j:ℤ)-i) = p.path j := by
  obtain ⟨l,g,f⟩ := extend p.path p.adj p.crit.1 (grow T hd)
  have a : Anchored d (l (0+i)) p.tag := by
    have r : 0 < d false := by have := hd false;omega
    rw [zero_add,f i m,p.anchor,Anchored,here,anchor_eq r]
    exact ⟨rfl,p.valid⟩
  let v : Line d := assemble (fun k => l (k+i)) p.tag a fun b c =>
    (g _ _).trans (by rw [add_sub_add_right_eq_sub])
  exact ⟨v,rfl,fun j h => by change l _ = _;rw [sub_add_cancel,f j h]⟩

lemma bound (p : Sample T i) (hd : ∀ b, 2 ≤ d b) (m : i ≤ T.r) (j : ℕ) (u : j ≤ T.r) :
    p.path j ∈ disk (here d c i) T.r := by
  obtain ⟨l,_,h⟩ := p.extendible hd m
  rw [← p.anchor,← h j u,← h i m,sub_self]
  change δ _ _ ≤ T.r
  rw [site_root]
  omega

lemma finite (S : Series.{v} d h c) (T : Term.{v} d h c) (m : i ≤ T.r) : Finite (Sample T i) := by
  let _ := (S.disk_fin (here d c i) T.r).to_subtype
  let _ := (S.star_finite (here d c (i+1))).to_subtype
  let f (p : Sample T i) : (tree d).neighborSet (here d c (i+1)) ×
      (Fin (T.r+1) → disk (here d c i) T.r) :=
    (⟨_,p.valid⟩,fun j => ⟨_,p.bound S.pos m j (by omega)⟩)
  exact Finite.of_injective f (fun p q e =>
    ext (congrArg (fun z => z.1.val) e) fun j l =>
      congrArg (fun z => (z.2 ⟨j,by omega⟩).val) e)
end Sample
end PathLaw
end
end GS
