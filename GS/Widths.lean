module

public import GS.SectionTen
public import GS.CompactIndex

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

def pointFix (A : Set S.D) : Subgroup S.HH where
  carrier := {g | ∀ z ∈ A, S.rot g z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} u v z h => by rw [S.rot_mul,v z h,u z h]
  inv_mem' := fun {a} u z h => by simpa only [u z h] using S.rot_inv a z

lemma point_closed (A : Set S.D) : IsClosed (pointFix S A : Set S.HH) := by
  change IsClosed {g : S.HH | ∀ z ∈ A, S.rot g z = z}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  have t : IsOpen {g : S.HH | S.rot g z ≠ z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro g m
    exact mem_of_superset ((rot_open S z (S.rot g z)).mem_nhds (show g ∈ _ from rfl)) fun a e =>
      show S.rot a z ≠ z from (show S.rot a z = S.rot g z from e).trans_ne m
  exact isOpen_compl_iff.mp t

lemma point_open_fin {A : Set S.D} (h : A.Finite) : IsOpen (pointFix S A : Set S.HH) := by
  change IsOpen {g : S.HH | ∀ z ∈ A, S.rot g z = z}
  simp only [Set.ofPred_forall]
  exact h.isOpen_biInter (fun z _ => rot_open S z z)

def width (a : ℕ) (x : Node d) : Subgroup S.HH :=
  if a = 0 then S.upstairsK x else
    S.upstairsK x ⊓ (S.smallH.comap S.rho ⊓ pointFix S {z | hit S a x z})

lemma width_zero (x : Node d) : width S 0 x = S.upstairsK x := by simp [width]
lemma width_le (a : ℕ) (x : Node d) : width S a x ≤ S.upstairsK x := by
  unfold width;split
  · exact le_rfl
  exact inf_le_left

lemma width_co (a : ℕ) (x : Node d) : CO (width S a x) := by
  have t : IsOpen (width S a x : Set S.HH) := by
    unfold width;split
    · exact (S.upstairs_open x).2
    have e : {z : S.D | hit S a x z}.Finite := by
      exact Set.Finite.of_finite_image (f:=fun z : S.D => z.val)
        (Set.Finite.subset (show (S.F x a : Set S.Q).Finite from S.f_fin x a) (by rintro _ ⟨z,m,rfl⟩;exact m))
        Subtype.val_injective.injOn
    exact (S.upstairs_open x).2.inter ((S.H₀_open.preimage S.rho_cont).inter (point_open_fin S e))
  exact ⟨(S.upstairs_open x).1.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ t)
    (width_le S a x),t⟩

lemma width_anti (x : Node d) {a b : ℕ} (e : a ≤ b) : width S b x ≤ width S a x := by
  by_cases z : a = 0
  · rw [z,width_zero];exact width_le S _ _
  rw [width,width,ite_eq_right z,ite_eq_right (by omega : b ≠ 0)]
  exact fun g h => ⟨h.1,h.2.1,fun u t => h.2.2 u (S.fm x e t)⟩

lemma width_push (g : S.HH) (a : ℕ) (x : Node d) :
    cj g (width S a x) ≤ width S a (S.rho g • x) := by
  rintro _ ⟨b,h,rfl⟩
  have e := mem_stabilizer_iff.mp (show S.rho b ∈ S.K x from width_le S _ _ h)
  have f : g*b*g⁻¹ ∈ S.upstairsK (S.rho g • x) := by
    change S.rho (g*b*g⁻¹) ∈ S.K _
    apply mem_stabilizer_iff.mpr
    rw [map_mul,map_inv,map_mul,mul_smul,inv_smul_smul,mul_smul,e]
  change g*b*g⁻¹ ∈ _
  unfold width at h ⊢
  split
  · exact f
  next v =>
    rw [ite_eq_right v] at h
    refine ⟨f,?_,?_⟩
    · change S.rho (g*b*g⁻¹) ∈ S.smallH
      rw [map_mul,map_inv,map_mul]
      exact Subgroup.Normal.conj_mem _ h.2.1 _
    intro z m
    obtain ⟨y,rfl⟩ := (S.rot g).surjective z
    rw [S.rot_mul,S.rot_inv,S.rot_mul,h.2.2 y ((hit_rot S _ _ _ _).mp m)]

lemma width_cj (g : S.HH) (a : ℕ) (x : Node d) :
    cj g (width S a x) = width S a (S.rho g • x) := by
  apply le_antisymm (width_push S _ _ _)
  have u := cj_mono g (width_push S g⁻¹ a (S.rho g • x))
  rw [cj_cancel,map_inv,inv_smul_smul] at u;exact u

end PathLaw
end
end GS
