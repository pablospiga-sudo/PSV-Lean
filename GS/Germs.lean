module

public import GS.Quasi

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}

variable [TopologicalSpace G]
lemma NearLe.refl (A : Subgroup G) : NearLe A A := Eventually.of_forall fun _ h => h
lemma NearLe.trans (h : NearLe A B) (k : NearLe B C) : NearLe A C :=
  (h.and k).mono fun _ m => m.2 ∘ m.1

lemma NearLe.conj [IsTopologicalGroup G] (h : NearLe A B) (b : G) : NearLe (cj b A) (cj b B) :=
  ((pull_tend b).eventually h).mono fun _ e m => cj_iff.mpr (e (cj_iff.mp m))

lemma near_iff_co [Clean G] : NearLe A B ↔ ∃ U : Subgroup G, CO U ∧ A ⊓ U ≤ B := by
  constructor
  · intro h
    obtain ⟨U,u,f⟩ := Clean.base _ h
    exact ⟨U,u,fun _ m => f _ m.2 m.1⟩
  rintro ⟨U,u,f⟩
  exact (near_open u.2).mono fun _ m h => f ⟨h,m⟩

lemma near_eq_co [Clean G] : NearEq A B ↔ ∃ U : Subgroup G, CO U ∧ A ⊓ U = B ⊓ U := by
  constructor
  · intro h
    obtain ⟨U,u,f⟩ := Clean.base _ h
    refine ⟨U,u,Subgroup.ext fun a => ?_⟩
    exact ⟨fun m => ⟨(f a m.2).mp m.1,m.2⟩,fun m => ⟨(f a m.2).mpr m.1,m.2⟩⟩
  rintro ⟨U,u,f⟩
  filter_upwards [near_open u.2] with g m
  have e := SetLike.ext_iff.mp f g
  simpa only [Subgroup.mem_inf,m,and_true] using e

/-- An equivalence class represented by its lower set for local inclusion. -/
structure Germ (G : Type u) [Group G] [TopologicalSpace G] where
  lower : Set (Subgroup G)
  witness : ∃ A : Subgroup G, LocN A ∧ IsClosed (A : Set G) ∧ lower = {B | NearLe B A}

namespace Germ
variable {a b c : Germ G}

def of (n : LocN A) (k : IsClosed (A : Set G)) : Germ G := ⟨_,A,n,k,rfl⟩
def rep (a : Germ G) := a.witness.choose
lemma loc (a : Germ G) : LocN a.rep := a.witness.choose_spec.1
lemma closed (a : Germ G) : IsClosed (a.rep : Set G) := a.witness.choose_spec.2.1
lemma lower_eq (a : Germ G) : a.lower = {B | NearLe B a.rep} := a.witness.choose_spec.2.2
lemma ext (h : a.lower = b.lower) : a = b := by cases a; cases b; congr

instance : PartialOrder (Germ G) := PartialOrder.lift lower fun _ _ => ext

lemma of_rep (a : Germ G) : of a.loc a.closed = a := ext a.lower_eq.symm

lemma of_le {n : LocN A} {m : LocN B} {k : IsClosed (A : Set G)} {l : IsClosed (B : Set G)} :
    of n k ≤ of m l ↔ NearLe A B :=
  ⟨fun h => h (show A ∈ (of n k).lower from NearLe.refl A),
    fun h => show (of n k).lower ⊆ (of m l).lower from fun _ u => NearLe.trans u h⟩

lemma of_eq {n : LocN A} {m : LocN B} {k : IsClosed (A : Set G)} {l : IsClosed (B : Set G)} :
    of n k = of m l ↔ NearEq A B := by
  rw [le_antisymm_iff,of_le,of_le]
  exact ⟨fun h => (h.1.and h.2).mono fun _ e => ⟨e.1,e.2⟩,
    fun h => ⟨h.mono fun _ e => e.mp,h.mono fun _ e => e.mpr⟩⟩

lemma le_rep : a ≤ b ↔ NearLe a.rep b.rep := by
  rw [← of_le (n := a.loc) (m := b.loc) (k := a.closed) (l := b.closed),of_rep,of_rep]

lemma represents {n : LocN A} {k : IsClosed (A : Set G)} : NearEq (of n k).rep A :=
  of_eq.mp (of_rep _)

def meet (a b : Germ G) := of (a.loc.inf b.loc) (a.closed.inter b.closed)
lemma lower_meet (a b : Germ G) : (meet a b).lower = a.lower ∩ b.lower := by
  rw [lower_eq a,lower_eq b]
  ext D
  change NearLe D (a.rep ⊓ b.rep) ↔ NearLe D a.rep ∧ NearLe D b.rep
  exact ⟨fun h => ⟨h.mono fun _ m k => (m k).1,h.mono fun _ m k => (m k).2⟩,
    fun h => (h.1.and h.2).mono fun _ m k => ⟨m.1 k,m.2 k⟩⟩

instance : SemilatticeInf (Germ G) where
  inf := meet
  inf_le_left a b := show (meet a b).lower ⊆ a.lower by rw [lower_meet]; exact Set.inter_subset_left
  inf_le_right a b := show (meet a b).lower ⊆ b.lower by rw [lower_meet]; exact Set.inter_subset_right
  le_inf a b c h k := show a.lower ⊆ (meet b c).lower by rw [lower_meet]; exact Set.subset_inter h k

lemma of_inf (n : LocN A) (m : LocN B) (k : IsClosed (A : Set G)) (l : IsClosed (B : Set G)) :
    of n k ⊓ of m l = of (n.inf m) (k.inter l) := by
  change meet _ _ = _
  unfold meet
  rw [of_eq]
  filter_upwards [represents (n := n) (k := k),represents (n := m) (k := l)] with g e f
  exact and_congr e f

variable [IsTopologicalGroup G] [T2Space G]
instance : BoundedOrder (Germ G) where
  top := of (open_loc (U := ⊤) isOpen_univ) isClosed_univ
  bot := of (A := ⊥) (Eventually.of_forall fun g => norm_iff.mpr (map_bot _)) isClosed_singleton
  le_top a := by
    rw [← a.of_rep]
    exact of_le.mpr (Eventually.of_forall fun _ _ => trivial)
  bot_le a := by
    rw [← a.of_rep]
    exact of_le.mpr (Eventually.of_forall fun _ m => (show (⊥ : Subgroup G) ≤ a.rep from bot_le) m)

omit [IsTopologicalGroup G] in
lemma zero {n : LocN A} {k : IsClosed (A : Set G)} : of n k = ⊥ ↔ Thin A := by
  rw [← le_bot_iff]
  exact of_le

lemma full {n : LocN A} {k : IsClosed (A : Set G)} : of n k = ⊤ ↔ IsOpen (A : Set G) := by
  rw [← top_le_iff]
  exact ⟨fun h => Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((of_le.mp h).mono fun _ m => m trivial),
    fun h => of_le.mpr ((near_open h).mono fun _ m _ => m)⟩

variable [Clean G]
def perp (a : Germ G) := of a.loc.qc a.loc.closed_qc
lemma perp_of (n : LocN A) (k : IsClosed (A : Set G)) :
    (of n k).perp = of n.qc n.closed_qc := by
  apply of_eq.mpr
  rw [qc_same (represents (n := n) (k := k))]
  exact Eventually.of_forall fun _ => Iff.rfl

theorem orth (a b : Germ G) : a ⊓ b = ⊥ ↔ b ≤ a.perp := by
  change of (a.loc.inf b.loc) (a.closed.inter b.closed) = ⊥ ↔ b ≤ a.perp
  rw [zero, near_orthogonal a.loc b.loc,← of_le (n := b.loc) (k := b.closed)
    (m := a.loc.qc) (l := a.loc.closed_qc),of_rep]
  rfl

omit [IsTopologicalGroup G] [T2Space G] in
theorem common (s : Set (Germ G)) (f : s.Finite) :
    ∃ U : Subgroup G, CO U ∧ ∀ a ∈ s, Inside U (a.rep ⊓ U) ∧
      NearEq (a.rep ⊓ U) a.rep := by
  obtain ⟨U,u,m⟩ := Clean.base _ ((eventually_all_finite f).mpr
    (show ∀ a ∈ s, ∀ᶠ g in 𝓝 (1 : G), g ∈ normalizer (a.rep : Set G) from fun a _ => a.loc))
  refine ⟨U,u,fun a h => ⟨⟨inf_le_right,fun _ b => norm_inf (m _ b _ h) (le_normalizer b)⟩,?_⟩⟩
  exact (near_open u.2).mono fun _ e => ⟨fun k => k.1,fun k => ⟨k,e⟩⟩

end Germ
end
end GS
