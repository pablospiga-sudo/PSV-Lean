module

public import GS.SectionFive

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A B : Subgroup G}

lemma thick_of_compact (k : IsCompact (A : Set G)) (n : Infinite A) : ¬ Thin A := by
  intro t
  let _ := t.discrete
  let _ := isCompact_iff_compactSpace.mp k
  exact n.not_finite finite_of_compact_of_discrete

lemma LocN.image {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {f : G →* P} (o : IsOpenMap f) (n : LocN A) : LocN (A.map f) := by
  have t := near_open (U := (normalizer (A : Set G)).map f) (o _ (LocN.iff_open.mp n) : IsOpen ((normalizer (A : Set G)).map f : Set P))
  refine t.mono ?_
  rintro _ ⟨g,m,rfl⟩
  apply norm_iff.mpr
  rw [← show (cj g A).map f = cj (f g) (A.map f) from by
    unfold cj
    rw [Subgroup.map_map,Subgroup.map_map]
    congr 1
    ext x
    simp, cj_id m]

omit [IsTopologicalGroup G] in
lemma thick_cut (h : ¬ Thin A) (o : IsOpen (B : Set G)) : ¬ Thin (A ⊓ B) := by
  intro k
  exact h ((k.and (near_open o)).mono fun _ m l => m.1 ⟨l,m.2⟩)

namespace LC
variable [T2Space G] [Clean G]
def side (a : LC G) := QC a.val.perp.rep

lemma side_norm (a : LC G) (g : G) : cj g (side a) = side (g • a) := by
  unfold side
  rw [qc_conj]
  apply qc_same
  exact (Germ.moved_iff _ _ _).mp (Germ.move_perp g a.val)

lemma side_fix {a : LC G} {g : G} (h : g ∈ side a) : g • a = a :=
  (supported_qc h).fixed

lemma side_anti {a b : LC G} (l : a ≤ b) : side a ≤ side b :=
  qc_anti (Germ.le_rep.mp (Germ.anti l))

lemma side_comm (a : LC G) : side aᶜ ≤ centralizer (side a : Set G) := by
  have l := a.val.perp.loc.qc
  have r : side aᶜ = QC (side a) := by
    change QC (a.val.perp.perp.rep) = QC (QC a.val.perp.rep)
    exact qc_same Germ.represents
  intro g h
  have m : g ∈ normalizer (side a : Set G) := norm_iff.mpr (by
    rw [side_norm,← compl_compl a,move_c,side_fix h])
  exact ((show (normalizer (side a : Set G)) ⊓ QC (side a) ≤ centralizer (side a : Set G)
    from (l.dom le_rfl).le.trans inf_le_right) (show g ∈ _ from ⟨m,r ▸ h⟩))

lemma split_exists (n : LocN A) (m : LocN B) (k : IsClosed (A : Set G)) (l : IsClosed (B : Set G))
    (p : ¬ Thin A) (q : ¬ Thin B) (e : A ≤ centralizer (B : Set G)) :
    ∃ a : LC G, a ≠ ⊥ ∧ a ≠ ⊤ := by
  let a := Germ.of n k
  let b := Germ.of m l
  have eq : b ⊓ a = ⊥ := by
    rw [show b = Germ.of m l from rfl,show a = Germ.of n k from rfl,Germ.of_inf,Germ.zero]
    exact (near_orthogonal m n).mpr (Eventually.of_forall fun _ h => cent_sub_qc (e h))
  have bn : b ≠ ⊥ := mt Germ.zero.mp q
  have an : a ≠ ⊥ := mt Germ.zero.mp p
  refine ⟨⟨a.perp,a.triple⟩,fun h => bn (eq_bot_iff.mpr (((Germ.orth a b).mp
    ((inf_comm _ _).trans eq)).trans_eq (congrArg Subtype.val h))),fun h => an ?_⟩
  have z := (Germ.orth a _).mpr (le_refl a.perp)
  rwa [show a.perp = ⊤ from congrArg Subtype.val h,inf_top_eq] at z

end LC

namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def NoPair := ∀ A B : Subgroup S.H, LocN A → LocN B → IsClosed (A : Set S.H) → IsClosed (B : Set S.H) → ¬ Thin A → ¬ Thin B →
  A ≤ centralizer (B : Set S.H) → False

def Atom (a : LC S.Bar) := a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ g : S.H, S.proj g • a ≠ a → S.proj g • a ≤ aᶜ

lemma atom_of_pair (h : ¬ S.NoPair) : ∃ a, S.Atom a := by
  unfold NoPair at h
  push Not at h
  obtain ⟨A,B,n,m,ca,cb,p,q,e⟩ := h
  let U := S.B (root d) 1
  let V (D : Subgroup S.H) := (D ⊓ U).map S.proj
  have props (D : Subgroup S.H) (r : LocN D) (s : IsClosed (D : Set S.H)) (t : ¬ Thin D) :
      LocN (V D) ∧ IsClosed (V D : Set S.Bar) ∧ ¬ Thin (V D) := by
    refine ⟨(r.inf (S.Bopen _ _).loc).image S.project_open,?_,?_⟩
    · exact ((S.Bopen (root d) 1).1.inter_left s |>.image S.project_cont).isClosed
    intro w
    apply thick_cut t (S.Bopen (root d) 1).2
    filter_upwards [S.proj_tend.eventually w] with g f u
    exact S.proj_inj (S.delta_B _) u.2 (one_mem _) ((f ⟨g,⟨u.1,u.2⟩,rfl⟩).trans
      (map_one S.proj).symm)
  obtain ⟨a,b,c⟩ := props A n ca p
  obtain ⟨f,g,j⟩ := props B m cb q
  have w : V A ≤ centralizer (V B : Set S.Bar) := by
    rintro _ ⟨u,hu,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [← map_mul,← map_mul,mem_centralizer_iff.mp (e.1 hu.1) v hv.1]
  obtain ⟨i,ni,ti⟩ := LC.split_exists a f b g c j w
  obtain ⟨z,mz,hz⟩ := LC.cells_hit (S.orbit_finite i) ni
  have li := (mz.2.1 i (mem_orbit_self _)).resolve_right fun r =>
    hz ((inf_comm _ _).trans ((LC.test i z).mpr r))
  refine ⟨z,mz.1,fun v => ti (top_le_iff.mp (v ▸ li)),?_⟩
  intro u ne
  have m' := LC.cells_move (U := ⊤) (T := orbit S.Bar i) (fun k _ j t => mem_orbit_of_mem_orbit _ t) (show S.proj u ∈ ⊤ from trivial) mz
  exact (LC.test _ _).mp (by rw [inf_comm];exact not_not.mp (mt (LC.cell_unique m' mz) ne))
end Series

end
end GS
