module

public import PSV.BlockCondition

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

variable (F : Family L D I)
include F

lemma Eligible.move (p : Eligible L I R y C) (k : g ∈ L) :
    Eligible L I (cj g R) (g • y) (cj g C) := by
  refine ⟨?_,cj_mono g p.high,?_,?_⟩
  · have u := cj_mono g p.low
    rw [arm,cj_inf,cj_stab] at u;exact u
  · intro a h
    have j : g⁻¹*a*g ∈ pin L R y := by
      have n := norm_conj g⁻¹ h.1.2
      rw [cj_inv,inv_inv] at n
      refine ⟨⟨L.mul_mem (L.mul_mem (L.inv_mem k) h.1.1) k,n⟩,mem_stabilizer_iff.mpr ?_⟩
      rw [mul_smul,mul_smul,mem_stabilizer_iff.mp h.2,inv_smul_smul]
    simpa [mul_assoc] using norm_conj g (p.norm j)
  have b : cj g (others I R) ≤ others I (cj g R) := by
    refine cj_sup_le ?_
    rintro A ⟨h,n⟩
    exact le_sSup (s:={Z | Z ∈ I ∧ Z ≠ cj g R}) ⟨F.moved g k _ h,fun e => n (by
      rw [← cj_inv g A,e,cj_inv])⟩
  have t := sup_le_sup b (le_refl (cj g C))
  rw [← show cj g (others I R ⊔ C) = cj g (others I R) ⊔ cj g C from map_sup _ _ _] at t
  intro x z
  obtain ⟨a,u,w⟩ := p.full (g⁻¹ • x) (g⁻¹ • z)
  refine ⟨_,t (cj_in g u),?_⟩
  change (g*a*g⁻¹) • x = z
  rw [mul_smul,mul_smul,show a • (g⁻¹ • x) = g⁻¹ • z from w,smul_inv_smul]

lemma Selected.move (p : Selected L I R y C) (k : g ∈ L) :
    Selected L I (cj g R) (g • y) (cj g C) := by
  refine ⟨p.toEligible.move F k,fun B l b => ?_⟩
  have u := b.move F (L.inv_mem k)
  have j := cj_mono g⁻¹ l
  rw [cj_inv,inv_smul_smul] at u
  rw [cj_inv] at j
  have w := cj_mono g (p.least _ j u)
  rwa [cj_cancel] at w

lemma Family.reach (m : R ∈ I) (b : B ∈ I) (y z : Ω) :
    ∃ g ∈ L, cj g R = B ∧ g • y = z := by
  obtain ⟨a,k,t⟩ := F.orbit R m B b
  obtain ⟨u,j,v⟩ := F.all (a • y) z
  exact ⟨u*a,L.mul_mem (F.inside j) k,by rw [cj_mul,t,cj_id (F.norm B b j)],
    by rw [mul_smul];exact v⟩

omit F in
lemma Selected.unique (p : Selected L I R y C) {a b : P} (u : a ∈ L) (v : b ∈ L)
    (k : cj a R = cj b R) (t : a • y = b • y) : cj a C = cj b C := by
  have n : b⁻¹*a ∈ pin L R y := by
    refine ⟨⟨L.mul_mem (L.inv_mem v) u,norm_iff.mpr ?_⟩,mem_stabilizer_iff.mpr ?_⟩
    · rw [cj_mul,k,cj_inv]
    rw [mul_smul,t,inv_smul_smul]
  have e := cj_id (p.norm n)
  rw [cj_mul] at e
  rw [← cj_cancel b (cj a C),e]

def Coherent (L : Subgroup P) (I : Set (Subgroup P)) (U : I → Ω → Subgroup P) :=
  ∀ (R B : I) (g : P), g ∈ L → cj g R.val = B.val → ∀ y, cj g (U R y) = U B (g • y)

lemma Family.equivariant [Finite Ω] [Nonempty Ω] :
    ∃ U : I → Ω → Subgroup P, Coherent L I U ∧ ∀ (R : I) y, Selected L I R.val y (U R y) := by
  obtain ⟨R,m,_,_,_⟩ := F.two
  let y := Classical.arbitrary Ω
  obtain ⟨C,p⟩ := F.select (R:=R) y
  have t (B : I) (z : Ω) := F.reach m B.property y z
  refine ⟨fun B z => cj (t B z).choose C,?_,?_⟩
  · intro A B g h l z
    obtain ⟨a,b,c⟩ := (t A z).choose_spec
    obtain ⟨d,e,f⟩ := (t B (g • z)).choose_spec
    dsimp only
    rw [← cj_mul]
    exact p.unique (L.mul_mem h a) d (by rw [cj_mul,b,l,e]) (by rw [mul_smul,c,f])
  intro B z
  obtain ⟨k,b,a⟩ := (t B z).choose_spec
  have j := p.move F k
  rwa [b,a] at j
end Blocks
end
end PSV
