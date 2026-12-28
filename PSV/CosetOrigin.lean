module

public import PSV.GeneratedCopies

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]
variable {C : Subgroup X} {σ : C ≃* C} {G : Type v} [Group G]
  {V : Type u} [MulAction G V]

namespace Realisation
variable (r : Realisation C σ G)

lemma inv_s : r.s⁻¹ = r.s := inv_eq_of_mul_eq_one_right r.sq

lemma overlap (a : X) : r.s*r.e a*r.s ∈ r.e.range ↔ a ∈ C := by
  refine ⟨r.back a,fun h => ?_⟩
  exact ⟨_,(r.act ⟨a,h⟩).symm⟩

/-- All normal subgroups of the ambient group contained in the vertex group
vanish. Apply rigidity to their pullbacks along the embedding. -/
lemma kill_normal (rig : Rigid C σ) (M : Subgroup G) (n : M.Normal)
    (h : M ≤ r.e.range) : M = ⊥ := by
  have t (a : X) (m : r.e a ∈ M) : r.s*r.e a*r.s ∈ M := by
    simpa only [r.inv_s] using n.conj_mem _ m r.s
  have z : M.comap r.e = ⊥ := by
    refine rig _ (n.comap _) (fun a m => r.back a (h (t a m))) (fun a m => ?_)
    change r.e (σ a).val ∈ M
    rw [← r.act];exact t _ m
  apply eq_bot_iff.mpr
  intro g u
  obtain ⟨a,rfl⟩ := h u
  have v : a ∈ M.comap r.e := u
  rw [z,mem_bot] at v
  rw [v,map_one];exact one_mem _

lemma core_free (rig : Rigid C σ) : r.e.range.normalCore = ⊥ :=
  r.kill_normal rig _ (normalCore_normal _) (normalCore_le _)

end Realisation

/-- A basepoint for the coset action, allowing independent universes. -/
structure Origin (r : Realisation C σ G) (V : Type u) [MulAction G V] where
  o : V
  moves : ∀ x : V, ∃ g : G, g • o = x
  fix : ∀ g : G, g • o = o ↔ g ∈ r.e.range

namespace Origin
variable {r : Realisation C σ G} (O : Origin r V)

include O in
lemma transitive : IsPretransitive G V := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := O.moves x
  obtain ⟨b,rfl⟩ := O.moves y
  exact ⟨b*a⁻¹,by rw [mul_smul,inv_smul_smul]⟩

include O in
lemma faithful (rig : Rigid C σ) : FaithfulSMul G V := by
  constructor
  intro a b h
  have v : b⁻¹*a ∈ r.e.range.normalCore := by
    intro g
    apply (O.fix _).mp
    rw [mul_smul,mul_smul,mul_smul,h,inv_smul_smul,smul_inv_smul]
  rw [r.core_free rig,mem_bot,inv_mul_eq_one] at v
  exact v.symm

def tip := r.s • O.o
lemma distinct : O.tip ≠ O.o := fun e => r.out ((O.fix r.s).mp e)
lemma fixes (a : X) : r.e a • O.o = O.o := (O.fix _).mpr ⟨a,rfl⟩

lemma fixes_tip (a : X) : r.e a • O.tip = O.tip ↔ a ∈ C := by
  rw [← r.overlap,← O.fix,mul_smul,mul_smul,← r.inv_s,inv_smul_eq_iff,r.inv_s];rfl

def arcMap (a : C) : ↥(stabilizer G O.o ⊓ stabilizer G O.tip : Subgroup G) :=
  ⟨r.e a.val,mem_stabilizer_iff.mpr (O.fixes _),mem_stabilizer_iff.mpr
    ((O.fixes_tip _).mpr a.property)⟩

theorem arc_order :
    Nat.card ↥(stabilizer G O.o ⊓ stabilizer G O.tip : Subgroup G) = Nat.card C := by
  refine Nat.card_congr (Equiv.ofBijective O.arcMap ⟨fun _ _ h =>
    Subtype.ext (r.inj (congrArg Subtype.val h)),?_⟩).symm
  rintro ⟨g,f,t⟩
  obtain ⟨a,rfl⟩ := (O.fix g).mp (mem_stabilizer_iff.mp f)
  exact ⟨⟨a,(O.fixes_tip a).mp (mem_stabilizer_iff.mp t)⟩,rfl⟩

end Origin
end Converse
end
end PSV
