module

public import PSV.Subtree

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace SmallerTree
variable {d j : ℕ} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X : Subgroup G} {r b g : G} {y : Node d}
local notation "o" => root d
local notation "E₀" => generatedBy X r

attribute [local instance] onTree

local notation "L₀" => Image E₀ o
local notation "π₀" => send E₀ o
variable (F : TreeEdge X r y)

def transportedBy (b : E₀) (g : X) : E₀ :=
  b * (⟨g.val,generators X r g.property⟩ : E₀) * b⁻¹

variable {z : Points.{u} (generatedBy X r) (root d)} {a : generatedBy X r}
variable (u : a.val • root d = point z)

include F u
lemma sent_fix (g : X) : π₀ (transportedBy a g) ∈ stabilizer L₀ z := by
  apply mem_stabilizer_iff.mpr
  apply point_inj
  rw [sent,← u]
  change (a.val*g.val*a.val⁻¹) • (a.val • o) = a.val • o
  rw [mul_smul,inv_smul_smul,mul_smul,mem_stabilizer_iff.mp (F.fix g.property)]

lemma lift_stab (b : E₀) (h : π₀ b ∈ stabilizer L₀ z) :
    ∃ g : X, transportedBy a g = b := by
  have t := congrArg point (mem_stabilizer_iff.mp h)
  rw [sent,← u] at t
  have m : (a⁻¹*b*a).val ∈ X := F.vertex (a⁻¹*b*a).property (by
    simp only [coe_mul,coe_inv,mul_smul,t,inv_smul_smul])
  exact ⟨⟨_,m⟩,show a*(a⁻¹*b*a)*a⁻¹ = b by simp [mul_assoc]⟩

lemma finite_at (f : Finite X) : Finite (stabilizer L₀ z) := by
  apply Finite.of_surjective (fun g : X => (⟨_,sent_fix F u g⟩ : stabilizer L₀ z))
  rintro ⟨k,m⟩
  obtain ⟨b,rfl⟩ := send_onto k
  obtain ⟨g,rfl⟩ := lift_stab F u b m
  exact ⟨g,rfl⟩

lemma action_at (N : Subgroup G) [N.Normal]
    (e : (graph E₀ o).neighborSet z ≃ Fin j) (η : Fin j → Node d)
    (w : ∀ i, η i = a.val⁻¹ • point (e.symm i).val) :
    Represents η (X ⊓ N) ((((N.subgroupOf E₀).map π₀).subgroupOf (stabilizer L₀ z)).map
      (starHom (preserves F.act) z e)) := by
  let f := starHom (preserves F.act) z e
  have eq (g : X) : Records η g.val (f ⟨_,sent_fix F u g⟩) := by
    intro i
    let k : stabilizer L₀ z := ⟨_,sent_fix F u g⟩
    have m := starHom_apply (preserves F.act) z e k (e.symm i)
    rw [e.apply_symm_apply] at m
    change g.val • η i = η (starHom _ _ _ k i)
    rw [w,w,m,e.symm_apply_apply]
    change g.val • (a.val⁻¹ • point (e.symm i).val) =
      a.val⁻¹ • ((a.val*g.val*a.val⁻¹) • point (e.symm i).val)
    rw [mul_smul,mul_smul,inv_smul_smul]
  constructor
  · intro g m
    let k : X := ⟨g,m.1⟩
    exact ⟨_,⟨⟨_,sent_fix F u k⟩,⟨transportedBy a k,Subgroup.Normal.conj_mem (H := N) g m.2 a.val,rfl⟩,
      rfl⟩,eq k⟩
  rintro _ ⟨⟨k,h⟩,m,rfl⟩
  change k ∈ (N.subgroupOf E₀).map π₀ at m
  obtain ⟨b,hb,rfl⟩ := m
  obtain ⟨g,rfl⟩ := lift_stab F u b h
  have n : g.val ∈ N := (mem_normalizer_iff.mp (all_norm a.val) g.val).mpr hb
  exact ⟨g.val,⟨g.property,n⟩,eq g⟩

omit u in
lemma data_at {H : Type w} [Group H] [MulAction H (Node d)] {A C : Subgroup H}
    (N : Subgroup G) [N.Normal] (f : Finite X) (p : StarPair A C y)
    (s : SameOn (sweep A y) A X) (t : SameOn (sweep A y) C (X ⊓ N))
    (fin : (sweep A y).Finite) :
    Data (graph.{u} E₀ o) ((N.subgroupOf E₀).map π₀) (sweep A y).ncard := by
  refine ⟨connected F,preserves F.act,?_,fun z => ?_⟩
  · intro z
    obtain ⟨a,u⟩ := onto_point z
    obtain ⟨e,w⟩ := localEquiv F a z u
    let _ := fin.to_subtype
    let l : sweep X y ≃ Fin (sweep A y).ncard :=
      (Set.equivOfEq s.sweeps).trans (Finite.equivFin _)
    let η (i) := (l.symm i).val
    have r : Set.range η = sweep A y := by
      apply Set.eq_of_subset_of_subset
      · rintro _ ⟨i,rfl⟩
        exact s.sweeps.le (l.symm i).property
      intro b h
      exact ⟨l ⟨b,s.sweeps.ge h⟩,congrArg Subtype.val (l.symm_apply_apply _)⟩
    have k (i) : η i = a.val⁻¹ • point ((e.trans l).symm i).val := by
      have m := w (e.symm (l.symm i))
      rw [e.apply_symm_apply] at m
      exact m
    refine ⟨e.trans l,p.image (Subtype.val_injective.comp l.symm.injective) r
      (s.transfer r ?_) (t.transfer r (action_at F u N _ η k))⟩
    have m := action_at F u ⊤ (e.trans l) η k
    rw [inf_top_eq,top_subgroupOf,map_top_of_surjective _ send_onto,top_subgroupOf,Subgroup.map_top] at m
    exact m
  obtain ⟨a,u⟩ := onto_point z
  exact finite_at F u f
end SmallerTree

end
end PSV
