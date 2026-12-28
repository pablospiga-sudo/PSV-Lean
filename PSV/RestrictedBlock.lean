module

public import PSV.TransportBlocks

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Blocks
variable {Ω : Type u}
local notation "P" => Equiv.Perm Ω
variable {L D R C B : Subgroup (Equiv.Perm Ω)} {I : Set (Subgroup (Equiv.Perm Ω))}
variable {x y z : Ω} {g : Equiv.Perm Ω}

lemma sweep_perm (g : P) (B : Subgroup P) (z : Ω) :
    g • sweep B z = sweep (cj g B) (g • z) := by
  ext a
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨_,⟨b,h,rfl⟩,rfl⟩
    exact ⟨_,cj_in g h,by rw [mul_smul,inv_smul_smul,mul_smul]⟩
  rintro ⟨_,⟨b,h,rfl⟩,rfl⟩
  exact ⟨b • z,⟨b,h,rfl⟩,by change _ = (g*b*g⁻¹) • (g • z); rw [mul_smul,inv_smul_smul,mul_smul]⟩

lemma sweep_stab (B : Subgroup P) (y : Ω) : B ≤ stabilizer P (sweep B y) := by
  intro g h
  apply mem_stabilizer_iff.mpr
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun a => by simpa using sweep_go h a,sweep_back h⟩

def restricted {j : ℕ} (η : Fin j → Ω) (B : Subgroup P) : Subgroup (Equiv.Perm (Fin j)) where
  carrier := {t | ∃ b ∈ B, Records η b t}
  one_mem' := ⟨1,one_mem _,fun _ => one_smul _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a,u,r⟩ ⟨b,w,t⟩
    exact ⟨a*b,B.mul_mem u w,r.mul t⟩
  inv_mem' := by
    rintro _ ⟨a,u,r⟩
    exact ⟨a⁻¹,B.inv_mem u,r.inv⟩

lemma represented {Y : Set Ω} {j : ℕ} (e : Y ≃ Fin j) (h : B ≤ stabilizer P Y) :
    Represents (fun i => (e.symm i).val) B (restricted (fun i => (e.symm i).val) B) := by
  refine ⟨fun g t => ?_,fun _ m => m⟩
  have v (z : Ω) : g z ∈ Y ↔ z ∈ Y := by
    have d := Set.mem_smul_set_iff_inv_smul_mem (a:=g) (A:=Y) (x:=g • z)
    rw [mem_stabilizer_iff.mp (h t),inv_smul_smul] at d
    exact d
  let b := g.subtypePerm (p:=fun x => x ∈ Y) v
  have r : Records (fun i => (e.symm i).val) g (e.permCongr b) := by
    intro i
    simp only [Equiv.permCongr_apply,e.symm_apply_apply]
    rfl
  exact ⟨_,⟨g,t,r⟩,r⟩

namespace Selected
variable (F : Family L D I) (m : R ∈ I) (p : Selected L I R y C)
local notation "X" => part L R y C
include p F m
lemma setwise : holder L R ⊓ stabilizer P (sweep C y) = X := by
  refine le_antisymm ?_ (le_inf (p.up F m) (by rw [← p.same];exact sweep_stab _ _))
  intro g h
  have v : g • y ∈ sweep C y := by
    have t : g • y ∈ g • sweep C y := Set.mem_smul_set.mpr ⟨y,sweep_self _ _,rfl⟩
    rwa [mem_stabilizer_iff.mp h.2] at t
  obtain ⟨a,b,c⟩ := decompose v
  have k : a⁻¹*g ∈ pin L R y := ⟨(holder L R).mul_mem
    ((holder L R).inv_mem (p.up F m (mem_sup_left b))) h.1,mem_stabilizer_iff.mpr c⟩
  simpa using (show a*(a⁻¹*g) ∈ X from mul_mem (mem_sup_left b) (mem_sup_right k))

lemma identifies : R ⊓ stabilizer P (sweep C y) = C := by
  refine le_antisymm ?_ (le_inf p.high (sweep_stab _ _))
  intro g h
  have n : g ∈ X := p.setwise F m ▸ (show g ∈ holder L R ⊓ stabilizer P (sweep C y) from
    ⟨F.fixed m (le_sSup m h.1),h.2⟩)
  obtain ⟨a,b,c⟩ := decompose (p.same.le ⟨g,n,rfl⟩)
  have k := p.low (show a⁻¹*g ∈ arm R y from
    ⟨R.mul_mem (R.inv_mem (p.high b)) h.1,mem_stabilizer_iff.mpr c⟩)
  simpa using C.mul_mem b k

lemma proper [Finite Ω] : 1 < (sweep C y).ncard ∧ (sweep C y).ncard < Nat.card Ω := by
  constructor
  · rw [Set.one_lt_ncard]
    by_contra! h
    apply F.omitOne _ m
    have t (z : Ω) : z ∈ sweep (others I R) y := by
      obtain ⟨q,u,a,b,rfl⟩ := p.cover F m z
      rw [h _ (show a • y ∈ sweep C y from ⟨a,b,rfl⟩) _ (sweep_self C y)]
      exact ⟨q,u,rfl⟩
    exact fun x z => sweep_between (t x) (t z)
  rw [← Set.ncard_univ]
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨Set.subset_univ _,fun t => F.not_full m ?_⟩
  exact fun x z => sweep_between (sweep_mono p.high _ (t (Set.mem_univ x)))
    (sweep_mono p.high _ (t (Set.mem_univ z)))
end Selected
end Blocks
end
end PSV
