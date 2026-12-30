module

public import GS.Boolean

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

namespace Germ
omit [Clean G] [T2Space G] in
section
def act (g : G) (a : Germ G) : Germ G :=
  of (a.loc.conj g) (show IsClosed (cj g a.rep : Set G) from
    by
    rw [show (cj g a.rep : Set G) = (fun x : G => g⁻¹*x*g) ⁻¹' (a.rep : Set G) from Set.ext fun _ => cj_iff]
    exact a.closed.preimage (show Continuous (fun x : G => g⁻¹*x*g) from
      (continuous_const.mul continuous_id).mul_const _))

lemma act_rep (g : G) (a : Germ G) : NearEq (act g a).rep (cj g a.rep) := represents

lemma act_eq (g : G) (a b : Germ G) : act g a = b ↔ NearEq (cj g a.rep) b.rep := by
  conv_lhs => rhs;rw [← of_rep b]
  unfold act
  rw [of_eq]

instance : MulAction G (Germ G) where
  smul := act
  one_smul a := (act_eq _ _ _).mpr (by rw [cj_one];exact Eventually.of_forall fun _ => Iff.rfl)
  mul_smul g h a := by
    apply (act_eq _ _ _).mpr
    rw [cj_mul]
    exact ((act_rep h a).conj g).symm.trans (act_rep g (act h a)).symm

lemma moved_iff (g : G) (a b : Germ G) : g • a = b ↔ NearEq (cj g a.rep) b.rep :=
  act_eq _ _ _

lemma moved_le (g : G) (a b : Germ G) (l : a ≤ b) : g • a ≤ g • b := by
  change act g a ≤ act g b
  unfold act
  rw [of_le]
  exact (le_rep.mp l).conj g

lemma stab_open (a : Germ G) : IsOpen (stabilizer G a : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  exact a.loc.mono fun g m => mem_stabilizer_iff.mpr ((moved_iff _ _ _).mpr
    (by rw [cj_id m];exact Eventually.of_forall fun _ => Iff.rfl))

end
lemma move_perp (g : G) (a : Germ G) : g • a.perp = (g • a).perp := by
  rw [moved_iff]
  have e : NearEq (a.perp).rep (QC a.rep) := represents
  have f : NearEq ((g • a).perp).rep (QC (g • a).rep) := represents
  refine (e.conj _).trans ?_
  rw [qc_conj,← qc_same (act_rep g a)]
  exact f.symm

end Germ
namespace LC
instance : MulAction G (LC G) where
  smul g a := ⟨g • a.val,by rw [← Germ.move_perp,← Germ.move_perp,a.property]⟩
  one_smul a := ext (one_smul _ a.val)
  mul_smul g h a := ext (mul_smul g h a.val)

theorem open_fix (a : LC G) : IsOpen (stabilizer G a : Set G) := by
  apply Subgroup.isOpen_mono _ a.val.stab_open
  exact fun _ h => mem_stabilizer_iff.mpr (ext (mem_stabilizer_iff.mp h))

def move (g : G) : LC G ≃o LC G where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro a b
    change g • a.val ≤ g • b.val ↔ a.val ≤ b.val
    exact ⟨fun h => by simpa only [inv_smul_smul] using Germ.moved_le g⁻¹ _ _ h,
      Germ.moved_le g _ _⟩

lemma move_c (g : G) (a : LC G) : g • aᶜ = (g • a)ᶜ := ext (Germ.move_perp _ _)
lemma move_meet (g : G) (a b : LC G) : g • (a ⊓ b) = g • a ⊓ g • b :=
  (move g).map_inf _ _
lemma move_join (g : G) (a b : LC G) : g • (a ⊔ b) = g • a ⊔ g • b :=
  (move g).map_sup _ _
lemma move_zero (g : G) : g • (⊥ : LC G) = ⊥ := (move g).map_bot
lemma move_top (g : G) : g • (⊤ : LC G) = ⊤ := (move g).map_top
lemma move_le (g : G) (a b : LC G) : g • a ≤ g • b ↔ a ≤ b := (move g).le_iff_le
lemma move_lt (g : G) (a b : LC G) : g • a < g • b ↔ a < b := (move g).lt_iff_lt

lemma finite_moves (c : CO U) (a : LC G) : ((fun g => g • a) '' (U : Set G)).Finite :=
  finite_values c.1 _ ((near_open a.open_fix).mono fun _ m h => by
    rw [mul_smul,mem_stabilizer_iff.mp m])

end LC
end
end GS
