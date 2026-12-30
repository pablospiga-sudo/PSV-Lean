module

public import GS.SectionSeven

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

namespace PathLaw
variable {d : Degrees} {r : ℕ} {x y : Node d}
local notation "δ" => SimpleGraph.dist (tree d)

def anchorAt (d : Degrees) (b : Bool) : Node d :=
  if b then if h : 0 < d false then ⟨[0],True.intro,h,fun _ => rfl⟩ else root d else root d

def parity (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => !(parity b i)

lemma anchor_eq (p : 0 < d false) (b : Bool) : colour (anchorAt d b) = b := by
  cases b <;> simp [anchorAt,p,colour,root,side]

lemma anchor_edge (p : 0 < d false) (b : Bool) :
    (tree d).Adj (anchorAt d b) (anchorAt d (!b)) := by
  have t : (tree d).Adj (anchorAt d false) (anchorAt d true) := by
    refine ⟨0,.inl ?_⟩
    simp [anchorAt,p,root]
  cases b
  · exact t
  exact t.symm

lemma grow {h : ℕ} {c : PairCode d} (T : Term.{v} d h c) (hd : ∀ i, 2 ≤ d i) (x y : Node d) :
    ∃ z, (tree d).Adj y z ∧ δ x z = δ x y + 1 := by
  obtain ⟨l,_⟩ := T.full.pair y
  let a := (l.symm ⟨0,by have := hd (colour y);omega⟩)
  let b := (l.symm ⟨1,by have := hd (colour y);omega⟩)
  have f := (biregular_tree d).dist_eq_dist_add_one_of_adj x (show (tree d).Adj y a.val from a.property)
  have g := (biregular_tree d).dist_eq_dist_add_one_of_adj x (show (tree d).Adj y b.val from b.property)
  rcases f with f|f
  · rcases g with g|g
    · have eq := unique_predecessor (biregular_tree d) (show (tree d).Adj a.val y from
        (show (tree d).Adj y a.val from a.property).symm)
        (show (tree d).Adj y b.val from b.property).symm (w := x) (by omega) (by omega)
      have v := l.symm.injective (show a = b from Subtype.ext eq)
      exact (Nat.zero_ne_one (congrArg Fin.val v)).elim
    exact ⟨_,b.property,g⟩
  exact ⟨_,a.property,f⟩

def Straight (l : ℤ → Node d) := ∀ i j, δ (l i) (l j) = (j-i).natAbs

lemma extend (p : ℕ → Node d) (adj : ∀ i < r, (tree d).Adj (p i) (p (i+1)))
    (endpts : δ (p 0) (p r) = r)
    (ex : ∀ x y : Node d, ∃ z, (tree d).Adj y z ∧ δ x z = δ x y + 1) :
    ∃ l : ℤ → Node d, Straight l ∧ ∀ i ≤ r, l i = p i := by
  choose f hf df using ex
  let next (q : Node d × Node d) := (f q.2 q.1,f (f q.2 q.1) q.2)
  let a (n : ℕ) := (next^[n] (p 0,p r)).1
  let b (n : ℕ) := (next^[n] (p 0,p r)).2
  have s (n) : a (n+1) = f (b n) (a n) := by unfold a b;rw [Function.iterate_succ_apply']
  have t (n) : b (n+1) = f (a (n+1)) (b n) := by rw [s];unfold a b;rw [Function.iterate_succ_apply']
  have span (n : ℕ) : δ (a n) (b n) = r+2*n := by
    induction n with
    | zero => exact endpts
    | succ n ih =>
      rw [t,df,s,dist_comm,df,dist_comm,ih]
      omega
  let l (i : ℤ) := if i < 0 then a i.natAbs else if i ≤ r then p i.toNat else b (i-r).toNat
  have mid (i : ℤ) (u : 0 ≤ i) (v : i ≤ r) : l i = p i.toNat := by simp [l,not_lt.mpr u,v]
  have left (i : ℤ) (u : i ≤ 0) : l i = a i.natAbs := by
    rcases u.eq_or_lt with rfl|u
    · exact mid 0 le_rfl (by omega)
    simp [l,u]
  have right (i : ℤ) (u : (r : ℤ) ≤ i) : l i = b (i-r).toNat := by
    rcases u.eq_or_lt with j|j
    · subst i; simp [mid _ (Int.natCast_nonneg r) le_rfl];rfl
    simp [l,not_le.mpr j,show ¬i<0 by omega]
  have step (i : ℤ) : (tree d).Adj (l i) (l (i+1)) := by
    by_cases h : i < 0
    · rw [left i (by omega),left (i+1) (by omega),show i.natAbs = (i+1).natAbs+1 by omega,s]
      exact (hf _ _).symm
    by_cases j : i < r
    · rw [mid _ (by omega) (by omega),mid _ (by omega) (by omega),show (i+1).toNat = i.toNat+1 by omega]
      exact adj _ (by omega)
    rw [right _ (by omega),right _ (by omega),show (i+1-(r:ℤ)).toNat = (i-r).toNat+1 by omega,t]
    exact hf _ _
  have bound (i j : ℤ) (h : i ≤ j) : δ (l i) (l j) ≤ (j-i).natAbs := by
    suffices ∀ n : ℕ, δ (l i) (l (i+n)) ≤ n by
      simpa only [show i+((j-i).natAbs:ℤ) = j by omega] using this (j-i).natAbs
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact (biregular_tree d).connected.dist_triangle.trans
        (Nat.add_le_add ih (dist_eq_one_iff_adj.mpr (step _)).le)
  have exact' (i j : ℤ) (h : i ≤ j) : δ (l i) (l j) = (j-i).natAbs := by
    let n := i.natAbs+j.natAbs
    have w : δ (l (-n)) (l (r+(n:ℤ))) = r+2*n := by
      rw [left _ (by omega),right _ (by omega),show (-(n:ℤ)).natAbs = n by omega,
        show ((r:ℤ)+n-r).toNat = n by omega,span]
    have u := bound (-n) i (by unfold n;omega)
    have v := bound j (r+n) (by unfold n;omega)
    have m : δ (l (-n)) (l (r+n)) ≤ δ (l (-n)) (l i) + (δ (l i) (l j) + δ (l j) (l (r+n))) :=
      (biregular_tree d).connected.dist_triangle.trans (Nat.add_le_add_left (biregular_tree d).connected.dist_triangle _)
    have k := bound i j h
    unfold n at *
    omega
  refine ⟨l,fun i j => ?_,fun i h => by rw [mid _ (by omega) (by omega),Int.toNat_natCast]⟩
  rcases le_total i j with u|u
  · exact exact' _ _ u
  rw [dist_comm,exact' j i u];omega
end PathLaw

end
end GS
