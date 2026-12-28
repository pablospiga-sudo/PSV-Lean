module

public import PSV.Near

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}

variable [TopologicalSpace G]
def QC (A : Subgroup G) : Subgroup G where
  carrier := {a | ∀ᶠ g in 𝓝 (1 : G), g ∈ A → Commute a g}
  one_mem' := Eventually.of_forall fun _ _ => Commute.one_left _
  mul_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun _ m u => (m.1 u).mul_left (m.2 u)
  inv_mem' := by
    intro a ha
    exact Eventually.mono ha fun _ h u => (h u).inv_left

lemma qc_iff : a ∈ QC A ↔ ∀ᶠ g in 𝓝 (1 : G), g ∈ A → Commute a g := Iff.rfl

lemma qc_anti (h : NearLe A B) : QC B ≤ QC A := fun _ m =>
  qc_iff.mpr ((h.and (qc_iff.mp m)).mono fun _ e u => e.2 (e.1 u))

lemma qc_same (h : NearEq A B) : QC A = QC B :=
  le_antisymm (qc_anti (h.mono fun _ e => e.mpr)) (qc_anti (h.mono fun _ e => e.mp))

abbrev delta (G : Type u) [Group G] [TopologicalSpace G] := QC (⊤ : Subgroup G)

lemma delta_iff : a ∈ delta G ↔ ∀ᶠ g in 𝓝 (1 : G), Commute a g :=
  ⟨fun h => (qc_iff.mp h).mono fun _ m => m trivial,
    fun h => qc_iff.mpr (h.mono fun _ m _ => m)⟩

lemma all_quiet {s : Set G} (fin : s.Finite) (h : s ⊆ delta G) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ a ∈ s, Commute a g :=
  (eventually_all_finite fin).mpr fun _ ha => delta_iff.mp (h ha)

variable [IsTopologicalGroup G]
lemma open_cent : a ∈ delta G ↔ IsOpen (centralizer ({a} : Set G) : Set G) := by
  rw [delta_iff]
  constructor
  · intro h
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    exact h.mono fun _ m => mem_centralizer_singleton_iff.mpr m.symm
  · intro h
    exact (near_open h).mono fun _ m => (mem_centralizer_singleton_iff.mp m).symm

lemma qc_move (b : G) : cj b (QC A) ≤ QC (cj b A) := by
  rintro _ ⟨a,m,rfl⟩
  apply qc_iff.mpr
  filter_upwards [(pull_tend b).eventually (qc_iff.mp m)] with g e k
  have t := (e (cj_iff.mp k)).map (MulAut.conj b).toMonoidHom
  simpa [MulAut.conj_apply,mul_assoc] using t

lemma qc_conj (b : G) (A : Subgroup G) : cj b (QC A) = QC (cj b A) := by
  apply le_antisymm (qc_move b)
  have t := cj_mono b (qc_move (A := cj b A) b⁻¹)
  rwa [cj_cancel,cj_inv] at t

lemma LocN.qc (h : LocN A) : LocN (QC A) :=
  h.mono fun g m => norm_iff.mpr (by rw [qc_conj,cj_id m])

instance delta_normal : (delta G).Normal := by
  constructor
  intro a ha b
  have m := qc_move b (cj_in b ha)
  rwa [cj_id (show b ∈ normalizer ((⊤ : Subgroup G) : Set G) from le_normalizer trivial)] at m

lemma comm_tend (a : G) : Tendsto (fun b : G => ⁅b,a⁆) (𝓝 1) (𝓝 1) := by
  simp only [commutatorElement_def]
  exact (((continuous_id.mul_const a).mul continuous_inv).mul_const _).tendsto' _ _ (by simp)

lemma quiet_if_small (h : ∀ᶠ b in 𝓝 (1 : G), ⁅b,a⁆ ∈ A) (d : Thin A) :
    a ∈ delta G :=
  delta_iff.mpr ((h.and ((comm_tend a).eventually d)).mono fun _ m =>
    (commutatorElement_eq_one_iff_commute.mp (m.2 m.1)).symm)

lemma thin_quiet (l : LocN A) (d : Thin A) : A ≤ delta G :=
  fun _ m => quiet_if_small (l.mono fun _ b => comm_of_norm b m) d

omit [IsTopologicalGroup G] in
lemma finite_thin [T1Space G] (h : (A : Set G).Finite) : Thin A := by
  let _ := h.fintype
  exact thin_of_discrete

lemma not_thin (l : LocN A) (q : A ⊓ delta G = ⊥) (n : A ≠ ⊥) :
    ¬Thin A := fun d => n (by rw [← q,inf_eq_left.mpr (thin_quiet l d)])
end
end PSV

