module
public import GS.Balls

/-! Movement from one side of the tree and detection by the action on one type. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}


structure Branch (Γ : SimpleGraph V) : Prop where
  acyclic : Γ.IsAcyclic
  spare : ∀ ⦃x y⦄, Γ.Adj x y → ∃ z, Γ.Adj x z ∧ z ≠ y

lemma midpoint (a : Γ.IsAcyclic) (n : x ≠ y) (e : Γ.Adj x u) (f : Γ.Adj u y)
    (j : Γ.Adj x w) (k : Γ.Adj w y) : u = w := by
  let p : Γ.Path x y := ⟨.cons e (.cons f .nil), by
    simp [Walk.isPath_def,e.ne,f.ne,n]⟩
  let q : Γ.Path x y := ⟨.cons j (.cons k .nil), by
    simp [Walk.isPath_def,j.ne,k.ne,n]⟩
  exact congrArg (fun z : Γ.Path x y => z.val.getVert 1) ((a.subsingleton_path x y).allEq p q)

lemma two_hops (p : Preserves Γ G) (H : Subgroup G)
    (m : ∀ v, Γ.Adj w v → StarTransitiveAt Γ H v)
    (a : x ∈ orbit H w) (e : Γ.Adj x u) (f : Γ.Adj u y) : y ∈ orbit H w := by
  obtain ⟨g,rfl⟩ := a
  have t := (p g.val w (g.val⁻¹ • u)).mpr (by rw [smul_inv_smul];exact e)
  have s := move_star p g.property (m _ t)
  rw [smul_inv_smul] at s
  obtain ⟨b,hb,_,h⟩ := s _ _ e.symm f
  exact ⟨(⟨b,hb⟩ : H)*g,(mul_smul _ _ _).trans h⟩

theorem one_side (p : Preserves Γ G) (c : Γ.Connected) (H : Subgroup G)
    (m : ∀ v, Γ.Adj w v → StarTransitiveAt Γ H v) (x : V) :
    x ∈ orbit H w ∨ ∀ y, Γ.Adj x y → y ∈ orbit H w := by
  refine spread c (P := fun x => x ∈ orbit H w ∨ ∀ y, Γ.Adj x y → y ∈ orbit H w)
    (x := w) (.inl (mem_orbit_self _)) ?_ x
  intro a b e r
  rcases r with r|r
  · exact .inr (fun _ f => two_hops p H m r e f)
  exact .inl (r b e)

theorem detect_one_side [FaithfulSMul G V] (p : Preserves Γ G) (c : Γ.Connected)
    (br : Branch Γ) (H : Subgroup G) (m : ∀ v, Γ.Adj w v → StarTransitiveAt Γ H v)
    {g : G} (gw : g • w = w) (cent : g ∈ centralizer (H : Set G))
    (near : ∀ v, ∃ y, Γ.Adj v y) : g = 1 := by
  have fixed (v : V) (a : v ∈ orbit H w) : g • v = v := by
    obtain ⟨b,rfl⟩ := a
    change g • b.val • w = b.val • w
    rw [← mul_smul,← mem_centralizer_iff.mp cent _ b.property,mul_smul,gw]
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro x
  rw [one_smul]
  rcases one_side p c H m x with a | b
  · exact fixed x a
  obtain ⟨u,e⟩ := near x
  obtain ⟨y,f,n⟩ := br.spare e
  have t := (p g _ _).mp e
  have q := (p g _ _).mp f
  rw [fixed _ (b _ e)] at t
  rw [fixed _ (b _ f)] at q
  exact midpoint br.acyclic n q.symm t f.symm e

section
variable {s : Degrees} {K : Type v} [Group K] [MulAction K (Node s)]
  {B : Subgroup K} {a b : Node s}

lemma same_side (p : Preserves (tree s) K) (H : Subgroup K)
    (m : ∀ v, (tree s).Adj a v → StarTransitiveAt (tree s) H v)
    (t : colour b = colour a) : b ∈ orbit H a := by
  refine spread (biregular_tree s).connected
    (P := fun x => (colour x = colour a → x ∈ orbit H a) ∧
      (colour x ≠ colour a → ∀ y, (tree s).Adj x y → y ∈ orbit H a))
    (x := a) ⟨fun _ => mem_orbit_self _,fun h => (h rfl).elim⟩ ?_ b |>.1 t
  rintro x y e ⟨u,v⟩
  have j := flip e
  constructor
  · intro l
    exact v (by rw [← l,j]; simp) y e
  intro l z f
  exact two_hops p H m (u (by
    rw [j] at l
    cases t₁ : colour x <;> cases t₂ : colour a <;> simp_all)) e f

theorem TreeData.move (D : TreeData s B) (t : colour b = colour a) :
    ∃ g : K, g • a = b := by
  obtain ⟨g,h⟩ := same_side D.act (⊤ : Subgroup K) (fun v _ => (D.pair v).star) t
  exact ⟨g.val,h⟩

theorem TreeData.branch (D : TreeData s B) (pos : ∀ i, 2 ≤ s i) : Branch (tree s) := by
  refine ⟨(biregular_tree s).2,?_⟩
  intro x y e
  obtain ⟨l,_⟩ := D.pair x
  obtain ⟨q⟩ := offStar_equiv e l
  have h := pos (colour x)
  obtain ⟨z,f,n⟩ := q.symm ⟨0,by omega⟩
  exact ⟨z,f,n⟩
end
end GS
