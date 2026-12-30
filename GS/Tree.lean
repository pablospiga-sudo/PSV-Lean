module
public import PSV.Lift

/-! A single countable tree for each pair of degrees. The empty word is of
type false. At every other vertex the label 0 goes back to the parent. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

abbrev Degrees := Bool → ℕ
def degrees (a b : ℕ) : Degrees := fun i => if i then b else a
def side : List ℕ → Bool
  | [] => false
  | _::l => !(side l)

def Valid (d : Degrees) : List ℕ → Prop
  | [] => True
  | a::l => Valid d l ∧ a < d (side l) ∧ (a = 0 → l = [])

abbrev Node (d : Degrees) := {l : List ℕ // Valid d l}
variable {d : Degrees}
def root (d : Degrees) : Node d := ⟨[],trivial⟩
def colour (x : Node d) := side x.val
def tree (d : Degrees) : SimpleGraph (Node d) where
  Adj x y := ∃ a : ℕ, y.val = a :: x.val ∨ x.val = a :: y.val
  symm := ⟨fun _ _ ⟨a,e⟩ => ⟨a,Or.symm e⟩⟩
  loopless := ⟨fun x ⟨a,e⟩ => by
    have t := congrArg List.length (e.elim id id)
    simp at t⟩

theorem flip {x y : Node d} (e : (tree d).Adj x y) : colour y = !(colour x) := by
  obtain ⟨a,h|h⟩ := e <;> simp [colour,h,side]

lemma root_reach (x : Node d) : (tree d).Reachable (root d) x := by
  obtain ⟨l,h⟩ := x
  induction l with
  | nil => exact Reachable.refl _
  | cons a l ih =>
    exact (ih h.1).trans (Adj.reachable ⟨a,.inl rfl⟩)

theorem biregular_tree (d : Degrees) : (tree d).IsTree := by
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

theorem keeps_colour {k : Equiv.Perm (Node d)} (p : PreservesPerm (tree d) k)
    {x : Node d} (t : colour (k x) = colour x) : ∀ a, colour (k a) = colour a := by
  refine spread (biregular_tree d).connected (P := fun a => colour (k a) = colour a) t ?_
  intro a b e r
  rw [flip ((p a b).mp e),flip e,r]

variable {V : Type u} {Γ : SimpleGraph V} {P : Bool → V → Prop}

/-- At the vertex represented by l, the next letter indexes a neighbour. -/
structure Frame (d : Degrees) (Γ : SimpleGraph V) (P : Bool → V → Prop) (l : List ℕ) where
  v : V
  ok : P (side l) v
  lab : Fin (d (side l)) ≃ Γ.neighborSet v

structure Charts (d : Degrees) (Γ : SimpleGraph V) (P : Bool → V → Prop) where
  label : ∀ i x, P i x → Fin (d i) ≃ Γ.neighborSet x
  step : ∀ i x y, P i x → Γ.Adj x y → P (!i) y

namespace Charts
variable (C : Charts d Γ P) {o : V} (ho : P false o)

/-- When creating a child, give the edge back to its parent the label zero. -/
noncomputable def next {l : List ℕ} (f : Frame d Γ P l) (a : ℕ) (h : a < d (side l)) :
    Frame d Γ P (a::l) :=
  let y := f.lab ⟨a,h⟩
  let hy := C.step _ _ _ f.ok y.property
  let e := C.label _ _ hy
  let b := e.symm ⟨f.v,y.property.symm⟩
  ⟨y.val,hy,(Equiv.swap (⟨0,Nat.zero_lt_of_lt b.isLt⟩ : Fin _) b).trans e⟩

noncomputable def atWord : ∀ l, Valid d l → Frame d Γ P l
  | [],_ => ⟨o,ho,C.label _ _ ho⟩
  | a::l,h => C.next (atWord l h.1) a h.2.1

noncomputable def proj (x : Node d) : V := (C.atWord ho x.val x.property).v
noncomputable def labels (x : Node d) : Fin (d (colour x)) ≃ Γ.neighborSet (C.proj ho x) :=
  (C.atWord ho x.val x.property).lab

lemma down {l : List ℕ} {a : ℕ} (h : Valid d (a::l)) :
    C.proj ho ⟨a::l,h⟩ = (C.labels ho ⟨l,h.1⟩ ⟨a,h.2.1⟩).val := rfl

lemma back_zero {l : List ℕ} {a : ℕ} (h : Valid d (a::l))
    (i : Fin (d (side (a::l)))) (z : i.val = 0) :
    (C.labels ho ⟨a::l,h⟩ i).val = C.proj ho ⟨l,h.1⟩ := by
  let f := C.atWord ho l h.1
  let y := f.lab ⟨a,h.2.1⟩
  let e := C.label _ _ (C.step _ _ _ f.ok y.property)
  let b := e.symm ⟨f.v,y.property.symm⟩
  let j : Fin (d (!side l)) := ⟨0,Nat.zero_lt_of_lt b.isLt⟩
  have eq : i = j := Fin.ext z
  change (((Equiv.swap j b).trans e) i).val = f.v
  rw [eq,Equiv.trans_apply,Equiv.swap_apply_left]
  exact congrArg Subtype.val (e.apply_symm_apply _)

end Charts
end GS
