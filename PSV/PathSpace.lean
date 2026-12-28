module

public import PSV.ExtendPath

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

abbrev Line (d : ℕ) := {l : ℤ → Pt (Node d) // l 0 = (root d : Node d) ∧ Straight l}
def site (l : Line d) (k : ℤ) : Node d := l.val k
lemma site_zero (l : Line d) : site l 0 = root d := l.property.1
lemma site_dist (l : Line d) (i j : ℤ) : δ (site l i) (site l j) = (j-i).natAbs := l.property.2 i j
lemma site_root (l : Line d) (i : ℤ) : δ o (site l i) = i.natAbs := by
  simpa only [site_zero,sub_zero] using site_dist l 0 i
lemma site_adj (l : Line d) (i : ℤ) (e : i.natAbs = 1) : (tree d).Adj o (site l i) :=
  dist_eq_one_iff_adj.mp ((site_root l i).trans e)

structure Sample (T : Term.{v} d h c) (i : ℕ) where
  path : ℕ → Node d
  anchor : path i = root d
  adj : ∀ j < T.r, (tree d).Adj (path j) (path (j+1))
  stop : ∀ j ≥ T.r, path j = path T.r
  crit : Critical (tree d) T.A c.2.2.val T.r (path 0) (path T.r)

namespace Sample
variable {T : Term.{v} d h c}
lemma ext {p q : Sample T i} (l : ∀ j ≤ T.r, p.path j = q.path j) : p = q := by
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

def move (p : Sample T i) (g : T.G) (b : g • p.path j = root d) : Sample T j where
  path k := g • p.path k
  anchor := b
  adj k h := (T.D.act g _ _).mp (p.adj _ h)
  stop k h := by rw [p.stop _ h]
  crit := move_crit g p.crit

lemma exists_sample (T : Term.{v} d h c) (a : 1 ≤ T.r) (p : c.2.2.val.Prime) (i : ℕ) :
    Nonempty (Sample T i) := by
  let _ : Fact (Nat.Prime c.2.2.val) := ⟨p⟩
  obtain ⟨x,hx⟩ := T.D.critical_exists T.L a T.P (root d)
  obtain ⟨w,_,e⟩ := (regular_tree d).connected.exists_path_of_dist x (root d)
  have f := e.trans hx.1
  obtain ⟨g,j⟩ := exists_smul_eq T.G (w.getVert i) (root d)
  refine ⟨⟨fun k => g • w.getVert k,j,fun k h => (T.D.act g _ _).mp
    (w.adj_getVert_succ (by omega)),?_,?_⟩⟩
  · intro k h
    rw [w.getVert_of_length_le (by omega : w.length ≤ k),w.getVert_of_length_le f.le]
  rw [w.getVert_zero,w.getVert_of_length_le f.le]
  exact move_crit g hx

lemma extendible (p : Sample T i) (hd : 2 ≤ d) (m : i ≤ T.r) :
    ∃ l : Line d, ∀ j ≤ T.r, site l ((j:ℤ)-i) = p.path j := by
  obtain ⟨l,g,f⟩ := extend p.path p.adj p.crit.1 (grow T.D.act hd)
  let v : Line d := ⟨fun k => l (k+i),by change l (0+i) = root d; rw [zero_add,f i m,p.anchor],fun a b =>
    (g _ _).trans (by rw [add_sub_add_right_eq_sub])⟩
  exact ⟨v,fun j h => by change l _ = _;rw [sub_add_cancel,f j h]⟩

lemma bound (p : Sample T i) (hd : 2 ≤ d) (m : i ≤ T.r) (j : ℕ) (u : j ≤ T.r) :
    p.path j ∈ disk (root d) T.r := by
  obtain ⟨l,h⟩ := p.extendible hd m
  rw [← h j u]
  change δ o _ ≤ T.r
  rw [site_root]
  omega

lemma finite (S : Series.{v} d h c) (T : Term.{v} d h c) (m : i ≤ T.r) : Finite (Sample T i) := by
  let _ := (S.disk_fin (root d) T.r).to_subtype
  have u := S.prime.two_le
  have v := c.2.2.isLt
  let f (p : Sample T i) (j : Fin (T.r+1)) : disk (root d) T.r :=
    ⟨_,p.bound (by omega) m j (by omega)⟩
  exact Finite.of_injective f (fun p q e => ext fun j l =>
    congrArg Subtype.val (congrFun e ⟨j,by omega⟩))
end Sample
end PathLaw

end
end PSV
