module

public import PSV.OrbitalGraph

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]
variable {G : Type v} [Group G] {V : Type u} [MulAction G V]
namespace Labelling
variable (P : Labelling X L) {σ : P.edge ≃* P.edge} {r : Realisation P.edge σ G}
  (O : Origin r V) (w : G)

lemma same_tip (a b : X) : r.e a • O.tip = r.e b • O.tip ↔ P.point a = P.point b := by
  rw [P.equal_point,← O.fixes_tip,map_mul,map_inv,mul_smul,inv_smul_eq_iff]

def star (i : Fin d) : O.graph.neighborSet (w • O.o) :=
  ⟨w • r.e (P.points i).choose • O.tip,
    w * r.e (P.points i).choose,by rw [mul_smul,O.fixes],mul_smul _ _ _⟩

lemma star_point (a : X) : (P.star O w (P.point a)).val = w • r.e a • O.tip :=
  congrArg (fun y => w • y) ((P.same_tip O _ a).mpr (P.points _).choose_spec)

lemma translate_origin (g : G) : g • O.o = w • O.o ↔ ∃ a : X, g = w * r.e a := by
  rw [← inv_smul_eq_iff,← mul_smul,O.fix,MonoidHom.mem_range]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,by rw [h,mul_inv_cancel_left]⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,(inv_mul_cancel_left _ _).symm⟩

lemma star_bijective : Function.Bijective (P.star O w) := by
  constructor
  · intro i j h
    obtain ⟨a,rfl⟩ := P.points i
    obtain ⟨b,rfl⟩ := P.points j
    have e := congrArg Subtype.val h
    rw [P.star_point,P.star_point] at e
    exact (P.same_tip O a b).mp (MulAction.injective w e)
  rintro ⟨y,g,h,rfl⟩
  obtain ⟨a,rfl⟩ := (P.translate_origin O w g).mp h
  exact ⟨_,Subtype.ext ((P.star_point O w a).trans (mul_smul _ _ _).symm)⟩

def coord := (Equiv.ofBijective (P.star O w) (P.star_bijective O w)).symm

lemma coord_point (a : X) : ((P.coord O w).symm (P.point a)).val = w • r.e a • O.tip :=
  P.star_point O w a

lemma local_map (g : stabilizer G (w • O.o)) (a : X) (h : g.val*w = w*r.e a) :
    starHom O.preserves (w • O.o) (P.coord O w) g = (P.proj a).val := by
  apply Equiv.Perm.ext
  intro i
  obtain ⟨b,rfl⟩ := P.points i
  have t := starHom_apply O.preserves (w • O.o) (P.coord O w) g
    ((P.coord O w).symm (P.point b))
  rw [Equiv.apply_symm_apply] at t
  rw [t,← Equiv.eq_symm_apply]
  apply Subtype.ext
  change g.val • ((P.coord O w).symm (P.point b)).val =
    ((P.coord O w).symm (P.proj a • P.point b)).val
  rw [← P.point_mul,P.coord_point,P.coord_point,← mul_smul,h,mul_smul,map_mul,mul_smul]

theorem locally : Locally O.preserves L := by
  intro x
  obtain ⟨u,rfl⟩ := O.moves x
  refine ⟨P.coord O u,le_antisymm ?_ ?_⟩
  · rintro _ ⟨g,rfl⟩
    have h : (g.val*u) • O.o = u • O.o := (mul_smul _ _ _).trans (mem_stabilizer_iff.mp g.property)
    obtain ⟨a,e⟩ := (P.translate_origin O u _).mp h
    rw [P.local_map O u g a e]
    exact (P.proj a).property
  intro k m
  obtain ⟨a,e⟩ := P.onto ⟨k,m⟩
  let g : stabilizer G (u • O.o) :=
    ⟨u*r.e a*u⁻¹,mem_stabilizer_iff.mpr (by rw [mul_smul,inv_smul_smul,mul_smul,O.fixes])⟩
  exact ⟨g,(P.local_map O u g a (inv_mul_cancel_right _ _)).trans (congrArg Subtype.val e)⟩

end Labelling
end Converse
end
end PSV
