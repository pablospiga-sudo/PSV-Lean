module
public import GS.Statement
public import PSV.Paper

/-! Reduction from two endpoint conditions on a connected graph to
the canonical biregular tree. Use the same labelling for both local groups. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

open PSV.Paper
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : Degrees} {x y : V} {A : Subgroup G} {p : Preserves Γ G} {k h : ℕ}

theorem At.transport [A.Normal] (r : At p A x k) (g : G) : At p A (g • x) k := by
  obtain ⟨e,w⟩ := r
  refine ⟨(move p x g).symm.trans e,?_⟩
  have full := image_eq p e g ⊤ inferInstance
  simp only [top_subgroupOf,Subgroup.map_top] at full
  rwa [image_eq p e g A inferInstance,full]

lemma step_orbit (r : At p A x k) (e : Γ.Adj x y) {a b : V}
    (m : ∃ g : G, g • x = a) (f : Γ.Adj a b) : ∃ g : G, g • y = b := by
  obtain ⟨g,rfl⟩ := m
  have u := (p g x (g⁻¹ • b)).mpr (by rw [smul_inv_smul]; exact f)
  obtain ⟨t,_,_,v⟩ := r.star _ _ e u
  exact ⟨g*t,by rw [mul_smul,v,smul_inv_smul]⟩

/-- No bipartition of the graph is chosen. If x,y are in the same orbit
then the two predicates can both hold at a vertex of the graph. -/
theorem labelled_cover [A.Normal] (e : Γ.Adj x y)
    (a : At p A x (d false)) (b : At p A y (d true)) :
    ∃ π, Covers (tree d) Γ π ∧ π (root d) = x ∧
        ∀ z : Node d, At p A (π z) (d (colour z)) := by
  let t (i : Bool) := if i then y else x
  let P (i : Bool) (z : V) := ∃ g : G, g • t i = z
  have pair (i : Bool) (z : V) (m : P i z) : At p A z (d i) := by
    obtain ⟨g,rfl⟩ := m
    cases i
    · exact a.transport g
    exact b.transport g
  let C : Charts d Γ P :=
    { label := fun i z m => (pair i z m).choose.symm
      step := by
        intro i u v m f
        cases i
        · exact step_orbit a e m f
        exact step_orbit b e.symm m f }
  obtain ⟨π,k,l,u⟩ := C.universal (o := x) (show P false x from ⟨1,one_smul _ _⟩)
  exact ⟨π,k,l,fun z => pair _ _ (u z)⟩

theorem graph_of_tree (r : BoundAt.{v} d h) : GraphAt.{u,v} d h := by
  obtain ⟨b,t⟩ := r
  refine ⟨b,?_⟩
  intro W K _ _ _ Δ c f a B n fi le i j e r s
  obtain ⟨π,C,hπ,pairs⟩ := labelled_cover (d := d) e r s
  subst i
  let _ := faith C (G := K) c
  have D : TreeData d (upstairs B π) := by
    refine ⟨up_act K π,fun g z => g.property.2.2 z,fun z => uppair C a z (pairs z),?_⟩
    intro z
    let _ := f (π z)
    exact Finite.of_equiv _ (stabilizerIso C a z).symm.toEquiv
  obtain ⟨y,u,rfl⟩ := C.back e
  have q := t (lifts K π) (upstairs B π) inferInstance inferInstance
    ((down_index K B π).trans le) D _ _ u
  exact (Nat.card_congr (edgeIso C a u).toEquiv.symm).le.trans q

end GS
