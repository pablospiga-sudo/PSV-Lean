module
public import GS.Cover

/-! Lift maps along the unique path from the empty word, then move the
specified starting point by connectedness. Adapted from PSV.Lift. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {X : Type w} {V : Type u} {T : SimpleGraph X} {Γ : SimpleGraph V}
variable {d : Degrees} {q : X → V} {π : Node d → V}

noncomputable def develop (C : Covers T Γ q) (f : Node d → V)
    (af : ∀ ⦃x y⦄, (tree d).Adj x y → Γ.Adj (f x) (f y))
    (b : X) (hb : q b = f (root d)) :
    ∀ (l : List ℕ) (h : Valid d l), {y : X // q y = f ⟨l,h⟩}
  | [],_ => ⟨b,hb⟩
  | a::l,h =>
    let t := develop C f af b hb l h.1
    let s := C.back (show Γ.Adj (q t.val) (f ⟨a::l,h⟩) from
      by rw [t.property]; exact af ⟨a,.inl rfl⟩)
    ⟨s.choose,s.choose_spec.2⟩

theorem lift_map (C : Covers T Γ q) (f : Node d → V)
    (af : ∀ ⦃x y⦄, (tree d).Adj x y → Γ.Adj (f x) (f y)) (x : Node d)
    (b : X) (hb : q b = f x) :
    ∃ k : Node d → X, k x = b ∧ (∀ v, q (k v) = f v) ∧
        ∀ ⦃v w⦄, (tree d).Adj v w → T.Adj (k v) (k w) := by
  let P (u : Node d) := ∀ b : X, q b = f u →
    ∃ k : Node d → X, k u = b ∧ (∀ v, q (k v) = f v) ∧
        ∀ ⦃v w⦄, (tree d).Adj v w → T.Adj (k v) (k w)
  suffices h : P x from h b hb
  refine spread (biregular_tree d).connected (P := P) (x := root d) ?_ ?_ x
  · intro y hy
    let k (v : Node d) := (develop C f af y hy v.val v.property).val
    have back_spec {u : X} {v : V} (t : Γ.Adj (q u) v) : T.Adj u (C.back t).choose :=
      (C.back t).choose_spec.1
    have step {u v : Node d} {a : ℕ} (e : v.val = a::u.val) : T.Adj (k u) (k v) := by
      obtain ⟨l,h⟩ := v
      change l = _ at e
      subst l
      unfold k
      simp only [develop]
      apply back_spec
      rw [(develop C f af y hy u.val u.property).property]
      exact af ⟨a,.inl rfl⟩
    refine ⟨k,rfl,fun v => (develop C f af y hy v.val v.property).property,?_⟩
    rintro u v ⟨a,e|e⟩
    · exact step e
    exact (step e).symm
  intro u v e ih y hy
  obtain ⟨z,a,t⟩ := C.back (show Γ.Adj (q y) (f u) by rw [hy]; exact af e.symm)
  obtain ⟨k,kz,eq,adj⟩ := ih z t
  exact ⟨k,C.unique (adj e) (by rw [kz]; exact a.symm) ((eq v).trans hy.symm),eq,adj⟩

variable {G : Type v} [Group G] [MulAction G V]

theorem lift_perm (C : Covers (tree d) Γ π) (p : Preserves Γ G)
    (g : G) (x y : Node d) (h : π y = g • π x) :
    ∃! k : Equiv.Perm (Node d), k x = y ∧
      (∀ a, π (k a) = g • π a) ∧ PreservesPerm (tree d) k := by
  have adj (a : G) : ∀ ⦃v w⦄, (tree d).Adj v w → Γ.Adj (a • π v) (a • π w) :=
    fun _ _ e => (p a _ _).mp (C.send e)
  obtain ⟨k,kx,ek,ak⟩ := lift_map C (fun v => g • π v) (adj g) x y h
  obtain ⟨l,ly,el,al⟩ := lift_map C (fun v => g⁻¹ • π v) (adj g⁻¹) y x (by rw [h,inv_smul_smul])
  have lk : l ∘ k = id := C.agrees (biregular_tree d).connected
    (fun _ _ a => al (ak a)) (fun _ _ a => a) (by intro a; simp [el,ek])
    (x := x) (by simp [kx,ly])
  have kl : k ∘ l = id := C.agrees (biregular_tree d).connected
    (fun _ _ a => ak (al a)) (fun _ _ a => a) (by intro a; simp [el,ek])
    (x := y) (by simp [kx,ly])
  let s : Equiv.Perm (Node d) := ⟨k,l,congrFun lk,congrFun kl⟩
  refine ⟨s,⟨kx,ek,fun a b => ⟨fun e => ak e,fun e => ?_⟩⟩,?_⟩
  · have t := al e
    change (tree d).Adj (s.symm (s a)) (s.symm (s b)) at t
    simpa using t
  rintro t ⟨tx,et,at'⟩
  exact Equiv.ext (congrFun (C.agrees (biregular_tree d).connected (f := t) (k := k)
    (fun _ _ a => (at' _ _).mp a) ak (fun v => (et v).trans (ek v).symm) (tx.trans kx.symm)))


end GS
