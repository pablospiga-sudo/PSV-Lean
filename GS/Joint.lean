module

public import GS.Motion

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series

def all : S.Parts := fun _ => ⊤
def small : S.Parts := fun i => (S.term i).A

def joint (B : S.Parts) : Subgroup S.Pair where
  carrier := {f | ∃ g, S.Realizes g f ∧ ∀ᶠ i in along, g i ∈ B i}
  one_mem' := ⟨1,S.realize_one,Eventually.of_forall fun _ => one_mem _⟩
  mul_mem' := by
    rintro a b ⟨g,u,m⟩ ⟨k,v,n⟩
    exact ⟨_,S.realize_mul u v,(m.and n).mono fun _ e => mul_mem e.1 e.2⟩
  inv_mem' := by
    rintro a ⟨g,u,m⟩
    exact ⟨_,S.realize_inv u,m.mono fun _ e => inv_mem e⟩

abbrev HH := S.joint S.all
abbrev AA := S.joint S.small

def view (B : S.Parts) := (S.joint B).map (MonoidHom.fst _ _)
abbrev H := S.view S.all
abbrev H₀ := S.view S.small

lemma all_mem {a : S.Pair} {g : S.Seq} (t : S.Realizes g a) : a ∈ S.HH :=
  ⟨g,t,Eventually.of_forall fun _ => trivial⟩

lemma le_all (B : S.Parts) : S.joint B ≤ S.HH := by
  rintro a ⟨_,t,_⟩
  exact S.all_mem t

lemma normal : Inside S.HH S.AA := by
  refine ⟨S.le_all _,?_⟩
  have conj {a b : S.Pair} (ma : a ∈ S.HH) (mb : b ∈ S.AA) : a*b*a⁻¹ ∈ S.AA := by
    obtain ⟨g,t,_⟩ := ma
    obtain ⟨k,u,m⟩ := mb
    exact ⟨_,S.realize_mul (S.realize_mul t u) (S.realize_inv t),
      m.mono fun i e => (S.term i).normal.conj_mem _ e (g i)⟩
  intro a ma
  apply mem_normalizer_iff.mpr
  intro b
  exact ⟨conj ma,fun t => by simpa [mul_assoc] using conj (inv_mem ma) t⟩

lemma image_normal {Y : Type w} [Group Y] (f : S.Pair →* Y) :
    Inside (S.HH.map f) (S.AA.map f) := by
  refine ⟨map_mono S.normal.1,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact S.AA.le_normalizer_map f (Subgroup.mem_map.mpr ⟨g,S.normal.2 hg,rfl⟩)

/-- Compare cosets using representatives that act on both sorts at once. -/
theorem idx {Y : Type w} [Group Y] (f : S.Pair →* Y) :
    0 < (S.AA.map f).relIndex (S.HH.map f) ∧ (S.AA.map f).relIndex (S.HH.map f) ≤ h := by
  classical
  let L := S.HH.map f
  let N := (S.AA.map f).subgroupOf L
  let Z := L ⧸ N
  have ex (z : Z) : ∃ (a : L) (b : S.Pair) (g : S.Seq),
      (a : Z) = z ∧ f b = a.val ∧ S.Realizes g b := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨b,⟨g,m,_⟩,e⟩ := a.property
    exact ⟨a,b,g,rfl,e,m⟩
  choose a b g ea eb r using ex
  let test (z : Z) (i : ℕ) : (S.term i).G ⧸ (S.term i).A := g z i
  have sep (x y : Z) (e : ∀ᶠ i in along, test x i = test y i) : x = y := by
    have m : (b x)⁻¹ * b y ∈ S.AA := ⟨_,S.realize_mul (S.realize_inv (r x)) (r y),
      e.mono (fun _ t => QuotientGroup.eq.mp t)⟩
    rw [← ea x,← ea y,QuotientGroup.eq]
    exact Subgroup.mem_map.mpr ⟨_,m,by rw [map_mul,map_inv,eb,eb];rfl⟩
  obtain ⟨fin,le⟩ := bound_test test sep (k := h)
    (Eventually.of_forall fun i => ⟨inferInstance,(S.term i).idx⟩)
  exact ⟨Nat.card_pos (α := Z),le⟩

theorem joint_index : 0 < S.AA.relIndex S.HH ∧ S.AA.relIndex S.HH ≤ h := by
  simpa only [Subgroup.map_id] using S.idx (MonoidHom.id S.Pair)

theorem view_index : 0 < S.H₀.relIndex S.H ∧ S.H₀.relIndex S.H ≤ h :=
  S.idx (MonoidHom.fst _ _)

lemma view_normal : Inside S.H S.H₀ := S.image_normal (MonoidHom.fst _ _)

theorem trans (x y : Node d) (eq : colour y = colour x) : ∃ a ∈ S.HH, a.1 x = y := by
  choose g e using fun n => (S.term n).full.move eq
  have m : S.Moves g x y := Eventually.of_forall e
  obtain ⟨a,t⟩ := S.realize m
  exact ⟨a,S.all_mem t,S.mv_only (t.1 x) m⟩

lemma distance {a : S.Pair} (m : a ∈ S.HH) (x y : Node d) :
    (tree d).dist (a.1 x) (a.1 y) = (tree d).dist x y := by
  obtain ⟨g,t,_⟩ := m
  obtain ⟨i,u,v⟩ := (Eventually.and (t.1 x) (t.1 y)).exists
  rw [← u,← v,(S.term i).D.dist]

theorem automorphism {a : S.Pair} (m : a ∈ S.HH) :
    PreservesPerm (tree d) a.1 ∧ ∀ x y, a.2 (x*y) = a.2 x * a.2 y := by
  refine ⟨fun x y => by rw [← dist_eq_one_iff_adj,← dist_eq_one_iff_adj,S.distance m],?_⟩
  obtain ⟨g,t,_⟩ := m
  intro x y
  apply Subtype.ext
  rw [Subgroup.coe_mul,← t.2,← t.2,← t.2,Subgroup.coe_mul]
  simp [mul_assoc]

end Series
end
end GS
