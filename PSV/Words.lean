module

public import PSV.Balls
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

abbrev Node (d : ℕ) := {l : List (Fin d) // l.IsChain (· ≠ ·)}
variable {d : ℕ}

def root (d : ℕ) : Node d := ⟨[],by simp⟩

def col (a : Fin d) (x y : Node d) : Prop :=
  y.val = a :: x.val ∨ x.val = a :: y.val

def tree (d : ℕ) : SimpleGraph (Node d) where
  Adj x y := ∃ a : Fin d, col a x y
  symm := ⟨fun _ _ ⟨a,e⟩ => ⟨a,Or.symm e⟩⟩
  loopless := ⟨fun x ⟨a,e⟩ => by
    have t := congrArg List.length (e.elim id id)
    simp at t⟩

lemma col_exists (x : Node d) (a : Fin d) : ∃ y, col a x y := by
  rcases x with ⟨_|⟨b,l⟩,h⟩
  · exact ⟨⟨[a],by simp⟩,.inl rfl⟩
  by_cases e : a = b
  · subst b; exact ⟨⟨l,h.tail⟩,.inr rfl⟩
  exact ⟨⟨a::b::l,List.isChain_cons_cons.mpr ⟨e,h⟩⟩,.inl rfl⟩

lemma col_only {x y z : Node d} {a : Fin d} (e : col a x y) (f : col a x z) : y = z := by
  have bad (w t : Node d) (h : w.val = a :: a :: t.val) : False := by
    have hh := w.property
    rw [h] at hh
    exact (List.isChain_cons_cons.mp hh).1 rfl
  rcases e with e|e <;> rcases f with f|f
  · exact Subtype.ext (e.trans f.symm)
  · exact (bad y z (by rw [e,f])).elim
  · exact (bad z y (by rw [f,e])).elim
  exact Subtype.ext (List.cons.inj (e.symm.trans f)).2

lemma root_reach (x : Node d) : (tree d).Reachable (root d) x := by
  obtain ⟨l,h⟩ := x
  induction l with
  | nil => exact Reachable.refl _
  | cons a l ih =>
    exact (ih h.tail).trans (Adj.reachable ⟨a,.inl rfl⟩)

theorem regular_tree (d : ℕ) : (tree d).IsTree := by
  classical
  let _ : Nonempty (Node d) := ⟨root d⟩
  refine ⟨⟨fun x y => (root_reach x).symm.trans (root_reach y)⟩,?_⟩
  intro x c hc
  obtain ⟨u,hu,mx⟩ := Finset.exists_max_image c.support.toFinset (fun z => z.val.length)
    ⟨x, by simp⟩
  have k := List.mem_toFinset.mp hu
  let t := c.rotate u k
  have ct : t.IsCycle := hc.rotate k
  have prev (v : Node d) (e : (tree d).Adj u v) (hv : v ∈ t.support) : v.val = u.val.tail := by
    have le := mx v (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u k).mp hv))
    obtain ⟨a,h|h⟩ := e
    · simp [h] at le
    rw [h,List.tail_cons]
  exact ct.snd_ne_penultimate (Subtype.ext
    ((prev _ (Walk.adj_snd ct.not_nil) (t.getVert_mem_support _)).trans
      (prev _ (Walk.adj_penultimate ct.not_nil).symm (t.getVert_mem_support _)).symm))

variable {X : Type w} {V : Type u} {T : SimpleGraph X} {Γ : SimpleGraph V}

structure Covers (T : SimpleGraph X) (Γ : SimpleGraph V) (q : X → V) : Prop where
  send : ∀ ⦃x y⦄, T.Adj x y → Γ.Adj (q x) (q y)
  back : ∀ ⦃x v⦄, Γ.Adj (q x) v → ∃ y, T.Adj x y ∧ q y = v
  unique : ∀ ⦃x y z⦄, T.Adj x y → T.Adj x z → q y = q z → y = z

/-- At each step swap two labels so the incoming colour points back. -/
noncomputable def chart (L : ∀ v, Fin d ≃ Γ.neighborSet v) (o : V) :
    List (Fin d) → Σ x, Fin d ≃ Γ.neighborSet x
  | [] => ⟨o,L o⟩
  | a::l =>
    let t := chart L o l
    let y := t.2 a
    let b := (L y.val).symm ⟨t.1,y.property.symm⟩
    ⟨y.val,(Equiv.swap a b).trans (L y.val)⟩

theorem universal (L : ∀ v, Fin d ≃ Γ.neighborSet v) (o : V) :
    ∃ q, Covers (tree d) Γ q ∧ q (root d) = o := by
  let q (x : Node d) := (chart L o x.val).1
  let lab (x : Node d) : Fin d ≃ Γ.neighborSet (q x) := (chart L o x.val).2
  have app {a : Fin d} {x y : Node d} (e : col a x y) : q y = (lab x a).val := by
    change (chart L o y.val).1 = ((chart L o x.val).2 a).val
    rcases e with h|h
    · simp only [h,chart]
    rw [h,chart]
    simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]
  refine ⟨q,⟨?_,?_,?_⟩,rfl⟩
  · rintro x y ⟨a,e⟩
    rw [app e]
    exact (lab x a).property
  · intro x v h
    let a := (lab x).symm ⟨v,h⟩
    obtain ⟨y,e⟩ := col_exists x a
    exact ⟨y,⟨a,e⟩,(app e).trans (congrArg Subtype.val ((lab x).apply_symm_apply _))⟩
  rintro x y z ⟨a,e⟩ ⟨b,f⟩ h
  have t := (lab x).injective (Subtype.ext ((app e).symm.trans (h.trans (app f))))
  subst b
  exact col_only e f

end PSV
