module

public import PSV.SectionSeven

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

namespace PathLaw
variable {d r : ℕ} {x y : Node d}
local notation "δ" => SimpleGraph.dist (tree d)

lemma root_length (x : Node d) : δ (root d) x = x.val.length := by
  have lower (x : Node d) : x.val.length ≤ δ (root d) x := by
    obtain ⟨w,_,e⟩ := (regular_tree d).connected.exists_path_of_dist (root d) x
    have q {u v : Node d} (p : (tree d).Walk u v) : v.val.length ≤ u.val.length + p.length := by
      induction p with
      | nil => simp
      | cons h _ ih =>
        rw [Walk.length_cons]
        obtain ⟨a,h|h⟩ := h <;> simp only [h,List.length_cons] at * <;> omega
    rw [← e];simpa [root] using q w
  apply le_antisymm _ (lower x)
  obtain ⟨l,h⟩ := x
  induction l with
  | nil => exact le_of_eq dist_self
  | cons a l ih =>
    let z : Node d := ⟨l,h.tail⟩
    have m : (tree d).Adj z ⟨a::l,h⟩ := ⟨a,Or.inl rfl⟩
    exact (regular_tree d).connected.dist_triangle.trans (Nat.add_le_add (ih h.tail)
      (dist_eq_one_iff_adj.mpr m).le)

lemma outward (hd : 2 ≤ d) (x : Node d) :
    ∃ y, (tree d).Adj x y ∧ δ (root d) y = δ (root d) x + 1 := by
  obtain ⟨_|⟨a,l⟩,h⟩ := x
  · let i : Fin d := ⟨0,by omega⟩
    exact ⟨⟨[i],by simp⟩,⟨i,.inl rfl⟩,by rw [root_length,root_length];rfl⟩
  have b : ∃ i : Fin d, i ≠ a := by
    by_cases v : a.val = 0
    · exact ⟨⟨1,by omega⟩,by intro e;have j := congrArg Fin.val e;dsimp at j;omega⟩
    exact ⟨⟨0,by omega⟩,fun e => v (congrArg Fin.val e.symm)⟩
  obtain ⟨i,n⟩ := b
  exact ⟨⟨i::a::l,List.isChain_cons_cons.mpr ⟨n,h⟩⟩,⟨i,.inl rfl⟩,by rw [root_length,root_length];rfl⟩

lemma grow {G : Type v} [Group G] [MulAction G (Node d)] [IsPretransitive G (Node d)]
    (p : Preserves (tree d) G) (hd : 2 ≤ d) (x y : Node d) :
    ∃ z, (tree d).Adj y z ∧ δ x z = δ x y + 1 := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G (root d) x
  obtain ⟨z,h,j⟩ := outward hd (g⁻¹ • y)
  let e : tree d ≃g tree d := ⟨MulAction.toPerm g,fun {_ _} => (p g _ _).symm⟩
  have v := e.dist_eq (root d) (g⁻¹ • y)
  change δ (g • root d) (g • g⁻¹ • y) = _ at v
  rw [smul_inv_smul] at v
  exact ⟨g • z,by simpa using (p g _ _).mp h,(e.dist_eq _ _).trans (j.trans (congrArg (· + 1) v.symm))⟩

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
      exact (regular_tree d).connected.dist_triangle.trans
        (Nat.add_le_add ih (dist_eq_one_iff_adj.mpr (step _)).le)
  have exact' (i j : ℤ) (h : i ≤ j) : δ (l i) (l j) = (j-i).natAbs := by
    let n := i.natAbs+j.natAbs
    have w : δ (l (-n)) (l (r+(n:ℤ))) = r+2*n := by
      rw [left _ (by omega),right _ (by omega),show (-(n:ℤ)).natAbs = n by omega,
        show ((r:ℤ)+n-r).toNat = n by omega,span]
    have u := bound (-n) i (by unfold n;omega)
    have v := bound j (r+n) (by unfold n;omega)
    have m : δ (l (-n)) (l (r+n)) ≤ δ (l (-n)) (l i) + (δ (l i) (l j) + δ (l j) (l (r+n))) :=
      (regular_tree d).connected.dist_triangle.trans (Nat.add_le_add_left (regular_tree d).connected.dist_triangle _)
    have k := bound i j h
    unfold n at *
    omega
  refine ⟨l,fun i j => ?_,fun i h => by rw [mid _ (by omega) (by omega),Int.toNat_natCast]⟩
  rcases le_total i j with u|u
  · exact exact' _ _ u
  rw [dist_comm,exact' j i u];omega
end PathLaw

end
end PSV
