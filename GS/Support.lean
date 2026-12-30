module

public import GS.ClassAction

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
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [Clean G]

namespace LC
variable {a b : LC G}

def Supported (g : G) (a : LC G) := ∀ z ≤ aᶜ, g • z = z

lemma Supported.fixed (s : Supported g a) : g • a = a :=
  compl_injective ((move_c g a).symm.trans (s aᶜ le_rfl))

lemma Supported.translate (s : Supported g a) (k : G) :
    Supported (k*g*k⁻¹) (k • a) := by
  intro z h
  rw [← move_c] at h
  have p := (move_le k⁻¹ _ _).mpr h
  rw [inv_smul_smul] at p
  rw [mul_smul,mul_smul,s _ p,smul_inv_smul]

lemma split_at (x a : LC G) : x ⊓ a ⊔ x ⊓ aᶜ = x := by rw [← inf_sup_left];simp

lemma Supported.commutes {h : G} (s : Supported g a) (t : Supported h b)
    (d : a ⊓ b = ⊥) (z : LC G) : g • h • z = h • g • z := by
  have l := (test b a).mp ((inf_comm _ _).trans d)
  have f := t a l
  have fc : h • aᶜ = aᶜ := by rw [move_c,f]
  have x : ∀ w ≤ a, g • w ≤ a := fun w m => ((move_le g w a).mpr m).trans_eq s.fixed
  have y : ∀ w ≤ aᶜ, h • w ≤ aᶜ := fun w m => ((move_le h w aᶜ).mpr m).trans_eq fc
  rw [← split_at z a]
  rw [move_join,move_join,move_join,move_join,t _ (inf_le_right.trans l),
    t _ ((x _ inf_le_right).trans l),s _ inf_le_right,s _ (y _ inf_le_right)]

lemma supported_qc (m : g ∈ QC a.val.perp.rep) : Supported g a := by
  intro z l
  have p : NearLe z.val.rep a.val.perp.rep := Germ.le_rep.mp l
  have h : g ∈ QC z.val.rep := qc_anti p m
  have q (b : G) (e : b ∈ QC z.val.rep) : NearLe z.val.rep (cj b z.val.rep) := by
    filter_upwards [qc_iff.mp e] with x k j
    apply cj_iff.mpr
    rw [(k j).inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
    exact j
  have r := (q g⁻¹ (inv_mem h)).conj g
  rw [cj_cancel] at r
  exact ext ((Germ.moved_iff _ _ _).mpr ((r.and (q g h)).mono fun _ e => ⟨e.1,e.2⟩))

def rigid (U : Subgroup G) (a : LC G) := U ⊓ QC a.val.perp.rep

lemma rigid_loc (o : CO U) (a : LC G) : LocN (rigid U a) :=
  o.loc.inf a.val.perp.loc.qc

lemma rigid_compact (o : CO U) (a : LC G) : IsCompact (rigid U a : Set G) :=
  o.1.inter_right a.val.perp.loc.closed_qc

theorem rigid_class (o : CO U) (a : LC G) :
    Germ.of (rigid_loc o a) (rigid_compact o a).isClosed = a.val := by
  refine Eq.trans ?_ a.property
  unfold Germ.perp
  apply Germ.of_eq.mpr
  exact (near_open o.2).mono fun _ e => ⟨fun h => h.2,fun h => ⟨e,h⟩⟩

lemma rigid_large (o : CO U) (n : a ≠ ⊥) : ¬ Thin (rigid U a) := by
  intro h
  exact n (ext ((rigid_class o a).symm.trans (Germ.zero.mpr h)))

theorem rigid_infinite (o : CO U) (n : a ≠ ⊥) : Infinite (rigid U a) := by
  apply Set.infinite_coe_iff.mpr
  exact fun f => rigid_large o n (finite_thin f)

lemma rigid_support (h : g ∈ rigid U a) : Supported g a := supported_qc h.2

end LC
end
end GS
