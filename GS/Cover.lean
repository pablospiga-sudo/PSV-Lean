module
public import GS.Tree

/-! Local bijectivity of the universal cover, with the two vertex types kept separate. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {d : Degrees} {V : Type u} {Γ : SimpleGraph V} {P : Bool → V → Prop}

namespace Charts
variable (C : Charts d Γ P) {o : V} (ho : P false o)

/-- A label picks exactly one vertex adjacent to x, even if it is the parent. -/
theorem labelled (x : Node d) (i : Fin (d (colour x))) :
    ∃! y, (tree d).Adj x y ∧ C.proj ho y = (C.labels ho x i).val := by
  obtain ⟨l,h⟩ := x
  by_cases k : i.val = 0 → l = []
  · let h' : Valid d (i.val::l) := ⟨h,i.isLt,k⟩
    refine ⟨⟨i.val::l,h'⟩,⟨⟨i.val,.inl rfl⟩,rfl⟩,?_⟩
    rintro ⟨m,hm⟩ ⟨⟨a,e|e⟩,q⟩
    · change m = a::l at e
      subst m
      have z := (C.labels ho ⟨l,h⟩).injective
        (Subtype.ext ((C.down ho hm).symm.trans q))
      exact Subtype.ext (congrArg (fun b => b::l) (congrArg Fin.val z))
    change l = a::m at e
    subst l
    let j : Fin (d (side (a::m))) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have z := (C.labels ho ⟨a::m,h⟩).injective
      (Subtype.ext ((C.back_zero ho h j rfl).trans q))
    exact (List.cons_ne_nil _ _ (k (congrArg Fin.val z.symm))).elim
  have z : i.val = 0 := by by_contra a; exact k (fun e => (a e).elim)
  cases l with
  | nil => exact (k (fun _ => rfl)).elim
  | cons a l =>
    refine ⟨⟨l,h.1⟩,⟨⟨a,.inr rfl⟩,(C.back_zero ho h i z).symm⟩,?_⟩
    rintro ⟨m,hm⟩ ⟨⟨b,e|e⟩,q⟩
    · change m = b::a::l at e
      subst m
      have u := (C.labels ho ⟨a::l,h⟩).injective
        (Subtype.ext ((C.down ho hm).symm.trans q))
      exact (List.cons_ne_nil _ _ (hm.2.2 ((congrArg Fin.val u).trans z))).elim
    exact Subtype.ext (List.cons.inj e).2.symm

lemma send {x y : Node d} (e : (tree d).Adj x y) :
    Γ.Adj (C.proj ho x) (C.proj ho y) := by
  have step {u v : Node d} {a : ℕ} (h : v.val = a::u.val) :
      Γ.Adj (C.proj ho u) (C.proj ho v) := by
    obtain ⟨l,m⟩ := v
    change l = _ at h
    subst l
    exact (C.labels ho u ⟨a,m.2.1⟩).property
  rcases e with ⟨_,h|h⟩
  · exact step h
  exact (step h).symm

theorem covers : Covers (tree d) Γ (C.proj ho) := by
  refine ⟨fun _ _ => C.send ho,?_,?_⟩
  · intro x v h
    obtain ⟨i,f⟩ := (C.labels ho x).surjective ⟨v,h⟩
    obtain ⟨y,⟨e,q⟩,_⟩ := C.labelled ho x i
    exact ⟨y,e,q.trans (congrArg Subtype.val f)⟩
  intro x y z e f h
  obtain ⟨i,b⟩ := (C.labels ho x).surjective ⟨_,C.send ho e⟩
  have u := (congrArg Subtype.val b).symm
  exact (C.labelled ho x i).unique ⟨e,u⟩ ⟨f,h.symm.trans u⟩

include C ho in
theorem universal : ∃ q, Covers (tree d) Γ q ∧ q (root d) = o ∧
    ∀ x : Node d, P (colour x) (q x) := by
  exact ⟨C.proj ho,C.covers ho,rfl,fun x => (C.atWord ho x.val x.property).ok⟩

end Charts
end GS
