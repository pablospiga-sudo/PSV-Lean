module

public import PSV.SectionFour
public import Mathlib.Topology.Algebra.OpenSubgroup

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

lemma cj_mul (a b : G) (A : Subgroup G) : cj (a*b) A = cj a (cj b A) := by
  rw [cj,cj,cj,Subgroup.map_map]
  rw [map_mul]
  rfl

lemma cj_inv (g : G) (A : Subgroup G) : cj g⁻¹ (cj g A) = A := by
  simpa using cj_cancel g⁻¹ A

lemma cj_one (A : Subgroup G) : cj 1 A = A := cj_id (one_mem _)

lemma cj_inf (g : G) (A B : Subgroup G) : cj g (A ⊓ B) = cj g A ⊓ cj g B :=
  Subgroup.map_inf _ _ _ (MulAut.conj g).injective

lemma cj_in (g : G) (h : a ∈ A) : g*a*g⁻¹ ∈ cj g A := ⟨a,h,rfl⟩

lemma cj_iff : a ∈ cj g A ↔ g⁻¹*a*g ∈ A := mem_map_equiv

lemma norm_iff : g ∈ normalizer (A : Set G) ↔ cj g A = A :=
  mem_normalizer_iff_map_conj_eq

lemma norm_inf (h : g ∈ normalizer (A : Set G)) (k : g ∈ normalizer (B : Set G)) :
    g ∈ normalizer ((A ⊓ B : Subgroup G) : Set G) :=
  norm_iff.mpr (by rw [cj_inf,cj_id h,cj_id k])

lemma norm_sup (h : g ∈ normalizer (A : Set G)) (k : g ∈ normalizer (B : Set G)) :
    g ∈ normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  apply norm_iff.mpr
  rw [show cj g (A ⊔ B) = cj g A ⊔ cj g B from map_sup _ _ _,cj_id h,cj_id k]

lemma norm_conj (b : G) (h : g ∈ normalizer (A : Set G)) :
    b*g*b⁻¹ ∈ normalizer (cj b A : Set G) := by
  apply norm_iff.mpr
  rw [cj_mul,cj_inv,cj_mul,cj_id h]

lemma comm_of_norm (h : a ∈ normalizer (B : Set G)) (k : b ∈ B) : ⁅a,b⁆ ∈ B :=
  B.mul_mem ((mem_normalizer_iff.mp h _).mp k) (B.inv_mem k)

lemma comm_in (h : a ∈ A) (k : b ∈ normalizer (A : Set G)) : ⁅a,b⁆ ∈ A := by
  simpa only [commutatorElement_inv] using A.inv_mem (comm_of_norm k h)

lemma norm_of_comm (h : ∀ a ∈ A, ∀ b ∈ B, ⁅a,b⁆ ∈ B) : A ≤ normalizer (B : Set G) := by
  have l (g : G) (m : g ∈ A) : cj g B ≤ B := by
    rintro _ ⟨b,hb,rfl⟩
    simpa only [commutatorElement_def,inv_mul_cancel_right,MulAut.conj_apply,
      MulEquiv.coe_toMonoidHom] using B.mul_mem (h g m b hb) hb
  exact fun g m => norm_of_cj (l _ m) (l _ (inv_mem m))

variable [TopologicalSpace G] [IsTopologicalGroup G]

def LocN (A : Subgroup G) := ∀ᶠ g in 𝓝 (1 : G), g ∈ normalizer (A : Set G)
def Thin (A : Subgroup G) := ∀ᶠ g in 𝓝 (1 : G), g ∈ A → g = 1
def NearLe (A B : Subgroup G) := ∀ᶠ g in 𝓝 (1 : G), g ∈ A → g ∈ B
def NearEq (A B : Subgroup G) := ∀ᶠ g in 𝓝 (1 : G), g ∈ A ↔ g ∈ B
def CO (U : Subgroup G) := IsCompact (U : Set G) ∧ IsOpen (U : Set G)

lemma LocN.iff_open : LocN A ↔ IsOpen (normalizer (A : Set G) : Set G) :=
  ⟨fun h => Subgroup.isOpen_of_mem_nhds _ (g := 1) h,fun h => h.mem_nhds (one_mem _)⟩

omit [IsTopologicalGroup G] in
lemma near_open (h : IsOpen (U : Set G)) : ∀ᶠ g in 𝓝 (1 : G), g ∈ U :=
  h.mem_nhds (one_mem U)

omit [IsTopologicalGroup G] in
lemma open_loc (h : IsOpen (U : Set G)) : LocN U :=
  (near_open h).mono fun _ m => le_normalizer m

omit [IsTopologicalGroup G] in
lemma LocN.inf (h : LocN A) (k : LocN B) : LocN (A ⊓ B) :=
  (h.and k).mono fun _ m => norm_inf m.1 m.2

lemma conj_tend (b : G) : Tendsto (fun g : G => b*g*b⁻¹) (𝓝 1) (𝓝 1) :=
  ((continuous_const.mul continuous_id).mul_const _).tendsto' _ _ (by simp)

lemma pull_tend (b : G) : Tendsto (fun g : G => b⁻¹*g*b) (𝓝 1) (𝓝 1) :=
  ((continuous_const.mul continuous_id).mul_const _).tendsto' _ _ (by simp)

lemma LocN.conj (h : LocN A) (b : G) : LocN (cj b A) := by
  filter_upwards [(pull_tend b).eventually h] with g hg
  simpa [mul_assoc] using norm_conj b hg

lemma NearEq.conj (h : NearEq A B) (b : G) : NearEq (cj b A) (cj b B) :=
  ((pull_tend b).eventually h).mono fun _ e => cj_iff.trans (e.trans cj_iff.symm)

omit [IsTopologicalGroup G] in
lemma NearEq.trans (h : NearEq A B) (k : NearEq B C) : NearEq A C :=
  (h.and k).mono fun _ e => e.1.trans e.2

omit [IsTopologicalGroup G] in
lemma NearEq.symm (h : NearEq A B) : NearEq B A := h.mono fun _ e => e.symm

lemma Thin.discrete (h : Thin A) : DiscreteTopology A := by
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  filter_upwards [(continuous_subtypeVal.tendsto (1 : A)).eventually h] with a ha
  exact Subtype.ext (ha a.property)

omit [IsTopologicalGroup G] in
lemma thin_of_discrete [DiscreteTopology A] : Thin A := by
  have h : ({1} : Set A) ∈ 𝓝 (1 : A) := by rw [nhds_discrete];simp
  rw [nhds_subtype,Filter.mem_comap] at h
  obtain ⟨s,m,k⟩ := h
  refine Filter.mem_of_superset (show s ∈ 𝓝 (1 : G) from m) fun g hg a => ?_
  exact congrArg (fun z : A => z.val) (show (⟨g,a⟩ : A) = 1 from k hg)

omit [IsTopologicalGroup G] in
lemma kill_thin (h : ¬ Thin A) {P : G → Prop} (p : ∀ᶠ g in 𝓝 (1 : G), P g) :
    ∃ a ∈ A, a ≠ 1 ∧ P a := by
  by_contra! no
  exact h (p.mono fun g hg m => by_contra fun ne => no g m ne hg)
end
end PSV

