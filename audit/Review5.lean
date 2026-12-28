import PSV

/-!
Downstream checks on the mathematical interface to Section 5.
The tests deliberately spell out local inclusion, quasi-centralisation and
the action by conjugation. No hypotheses about the orbits enter the tests.
-/
open PSV Subgroup MulAction
open scoped Pointwise
noncomputable section
namespace Review5
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Compactness is needed only for the subgroup on which we compute the index. -/
theorem compact_index (K V : Subgroup G) (k : IsCompact (K : Set G)) (o : IsOpen (V : Set G)) :
    (V.subgroupOf K).FiniteIndex := by
  let _ := isCompact_iff_compactSpace.mp k
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  exact Subgroup.quotient_finite_of_isOpen _ (o.preimage continuous_subtypeVal)

variable [T2Space G] [Clean G]
variable {A B : Subgroup G}

def centralisesNear (g : G) (A : Subgroup G) : Prop :=
  ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧
    ∀ a ∈ A, a ∈ V → g*a = a*g

omit [T2Space G] [IsTopologicalGroup G] in
theorem qc_test (g : G) (A : Subgroup G) : g ∈ QC A ↔ centralisesNear g A := by
  constructor
  · intro h
    obtain ⟨V,v,e⟩ := Clean.base _ (qc_iff.mp h)
    exact ⟨V,v.1,v.2,fun _ ha hv => (e _ hv ha).eq⟩
  rintro ⟨V,_,o,w⟩
  exact qc_iff.mpr ((near_open o).mono fun _ m k => w _ k m)

omit [T2Space G] [IsTopologicalGroup G] in
theorem order_test (n : LocN A) (m : LocN B) (k : IsClosed (A : Set G)) (l : IsClosed (B : Set G)) :
    Germ.of n k ≤ Germ.of m l ↔
      ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧ A ⊓ V ≤ B := by
  rw [Germ.of_le,near_iff_co]
  simp only [CO,and_assoc]

theorem class_test (n : LocN A) (m : LocN B)
    (k : IsClosed (A : Set G)) (l : IsClosed (B : Set G)) :
    Germ.of n k ⊓ Germ.of m l = ⊥ ↔
      ∃ V : Subgroup G, IsCompact (V : Set G) ∧ IsOpen (V : Set G) ∧
        ∀ b ∈ B, b ∈ V → centralisesNear b A := by
  rw [Germ.orth,Germ.perp_of,order_test]
  exact ⟨by rintro ⟨V,c,o,r⟩;exact ⟨V,c,o,fun _ a b => (qc_test _ _).mp (r ⟨a,b⟩)⟩,
    by rintro ⟨V,c,o,r⟩;exact ⟨V,c,o,fun _ h => (qc_test _ _).mpr (r _ h.1 h.2)⟩⟩

omit [T2Space G] in
theorem qc_dom (D U : Subgroup G) (o : IsOpen (U : Set G))
    (n : U ≤ normalizer (D : Set G)) (g : G) (h : g ∈ U) :
    centralisesNear g D ↔ ∀ d ∈ D, g*d = d*g := by
  rw [← qc_test]
  have f : LocN D := (near_open o).mono fun _ m => n m
  have eq := f.dom n
  exact ⟨fun m d md => (mem_centralizer_iff.mp
    (show g ∈ U ⊓ centralizer (D : Set G) from eq ▸ (show g ∈ U ⊓ QC D from ⟨h,m⟩)).2 d md).symm,
    fun m => cent_sub_qc (mem_centralizer_iff.mpr fun _ l => (m _ l).symm)⟩

variable {d h : ℕ} {c : PairCode d} (S : Series.{v} d h c)

theorem soluble_test (x : Node d) (D : Subgroup S.H)
    (ball : ∀ a ∈ D, a.val ∈ S.H₀ ∧ ∀ y, (tree d).dist x y ≤ 1 → a.val y = y)
    (o : IsOpen (normalizer (D : Set S.H) : Set S.H)) (s : Group.IsSolvable D) :
    D = ⊥ :=
  S.no_soluble (x := x) (fun _ m => in_ball.mpr (ball _ m)) (LocN.iff_open.mpr o) s

theorem arc_test {x y : Node d} (e : (tree d).Adj x y)
    (a : S.H) (m : a.val ∈ S.H₀) (hx : a.val x = x) (hy : a.val y = y)
    (o : IsOpen (centralizer ({a} : Set S.H) : Set S.H)) : a = 1 := by
  have t : a ∈ arcGroup S.smallH x y ⊓ delta S.H :=
    ⟨⟨m,mem_stabilizer_iff.mpr hx,mem_stabilizer_iff.mpr hy⟩,open_cent.mpr o⟩
  rwa [S.delta_arc e,Subgroup.mem_bot] at t

/-- State the conclusion without the LC type or a bundled group action.
The classes of all conjugates of D belong to one finite set. -/
theorem finite_labels (D : Subgroup S.Bar) (n : LocN D) (k : IsClosed (D : Set S.Bar))
    (r : (Germ.of n k).perp.perp = Germ.of n k) :
    ∃ F : Set (Germ S.Bar), F.Finite ∧
      ∀ g : S.Bar, ∃ a ∈ F, ∃ V : Subgroup S.Bar, IsCompact (V : Set S.Bar) ∧
        IsOpen (V : Set S.Bar) ∧
        (D.map (MulAut.conj g).toMonoidHom) ⊓ V = a.rep ⊓ V := by
  let a : LC S.Bar := ⟨Germ.of n k,r⟩
  refine ⟨_,(S.orbit_finite a).image (fun x : LC S.Bar => x.val),fun g => ?_⟩
  have v : NearEq a.val.rep D := Germ.represents (n := n) (k := k)
  have w := (Germ.moved_iff g a.val (g • a).val).mp rfl
  obtain ⟨V,o,h⟩ := near_eq_co.mp ((v.symm.conj g).trans w)
  exact ⟨_,⟨g • a,mem_orbit_iff.mpr ⟨g,rfl⟩,rfl⟩,V,o.1,o.2,h⟩

example : BooleanAlgebra (LC S.Bar) := inferInstance
#print axioms Review5.compact_index
#print axioms Review5.qc_test
#print axioms Review5.order_test
#print axioms Review5.class_test
#print axioms Review5.qc_dom
#print axioms Review5.soluble_test
#print axioms Review5.arc_test
#print axioms Review5.finite_labels
end Review5
end
