module

public import PSV.BlockFamily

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
namespace Selected
variable (F : Family L D I) (m : R ∈ I) (p : Selected L I R y C)
local notation "X" => part L R y C
local notation "Q" => others I R
include p

lemma normal : Inside X C := ⟨le_sup_left,sup_le le_normalizer p.norm⟩
lemma same : sweep X y = sweep C y := by
  refine Set.Subset.antisymm ?_ (sweep_mono le_sup_left _)
  rintro _ ⟨g,m,rfl⟩
  obtain ⟨a,u,b,v,rfl⟩ := factor_left p.norm m
  exact ⟨a,u,by rw [mul_smul,mem_stabilizer_iff.mp v.2]⟩
include F m

lemma up : X ≤ holder L R :=
  sup_le (p.high.trans ((le_sSup m).trans (F.fixed m))) inf_le_left

lemma cover (z : Ω) : ∃ q ∈ Q, ∃ a ∈ C, q • (a • y) = z := by
  obtain ⟨k,b,rfl⟩ := p.full y z
  obtain ⟨q,mq,a,u,rfl⟩ := factor_left ((p.high.trans
    ((le_sSup m).trans (F.fixed m))).trans F.rest_norm) b
  exact ⟨q,mq,a,u,(mul_smul _ _ _).symm⟩

lemma test (l : B ≤ C) (n : X ≤ normalizer (B : Set P)) (k : g ∈ B)
    (w : g ≠ 1) (f : g • z = z) : sweep X y ⊆ sweep B y := by
  have full : Transitive (Q ⊔ B) := by
    have t := (relative_iff_pointFixer F.rel.1 F.rel.2.1 F.rel.2.2.1).mp F.rel
      _ (F.inner _ m (p.high (l k))) w z f
    have j : conjugateSpan L g ≤ Q ⊔ B := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨u,h,rfl⟩
      by_cases d : cj u R = R
      · obtain ⟨q,mq,a,ma,b⟩ := p.cover F m (u • y)
        have tq := F.fixed m (Family.other mq)
        have r : (q*a)⁻¹*u ∈ pin L R y :=
          ⟨(holder L R).mul_mem ((holder L R).inv_mem ((holder L R).mul_mem tq (p.up F m (mem_sup_left ma)))) ⟨h,norm_iff.mpr d⟩,
           mem_stabilizer_iff.mpr (by rw [mul_smul,inv_smul_eq_iff,mul_smul,b])⟩
        have j : q⁻¹*u ∈ X := by
          simpa [mul_assoc] using (show a*((q*a)⁻¹*u) ∈ X from
            mul_mem (mem_sup_left ma) (mem_sup_right r))
        have v := (mem_normalizer_iff.mp (n j) g).mp k
        simpa [mul_assoc] using (show q*((q⁻¹*u)*g*(q⁻¹*u)⁻¹)*q⁻¹ ∈ Q ⊔ B from
          mul_mem (mul_mem (mem_sup_left mq) (mem_sup_right v)) (mem_sup_left (inv_mem mq)))
      have e : cj u R ≤ Q := le_sSup (s:={Z | Z ∈ I ∧ Z ≠ R}) ⟨F.moved u h _ m,d⟩
      exact mem_sup_left (e (cj_in u (p.high (l k))))
    intro x z
    obtain ⟨g,h,b⟩ := t x z
    exact ⟨g,j h,b⟩
  let T := arm R y
  have tx : T ≤ pin L R y := inf_le_inf ((le_sSup m).trans (F.fixed m)) le_rfl
  have b : Eligible L I R y (B ⊔ T) := by
    refine ⟨le_sup_right,(sup_le l p.low).trans p.high,?_,?_⟩
    · exact fun _ u => norm_sup (n (mem_sup_right u)) (norm_inf u.1.2 (le_normalizer u.2))
    intro x z
    obtain ⟨k,mk,r⟩ := full x z
    exact ⟨k,(sup_le_sup_left (show B ≤ B ⊔ T from le_sup_left) Q) mk,r⟩
  rw [p.same]
  rintro _ ⟨a,u,rfl⟩
  obtain ⟨v,hv,t,ht,rfl⟩ :=
    factor_left (tx.trans (le_sup_right.trans n)) (p.least _ (sup_le l p.low) b u)
  exact ⟨v,hv,by rw [mul_smul,mem_stabilizer_iff.mp ht.2]⟩

lemma relative : StarPair X C y := by
  refine ⟨p.normal,p.same.le,?_⟩
  rintro B l n g k ⟨⟨z,_,f⟩,b,_,u⟩
  exact p.test F m l n k (by intro j;rw [j,one_smul] at u;contradiction) f

lemma faithful (k : g ∈ R) (f : ∀ z ∈ sweep X y, g • z = z) : g = 1 := by
  by_contra v
  let A := C ⊓ fixingSubgroup P (sweep X y)
  have n : X ≤ normalizer (A : Set P) := fun _ h => norm_inf (p.normal.2 h) (norm_fix h y)
  have fy := f y (sweep_self _ _)
  have t := p.test F m inf_le_left n (g:=g)
    ⟨p.low ⟨k,mem_stabilizer_iff.mpr fy⟩,(mem_fixingSubgroup_iff _).mpr f⟩ v fy
  apply F.omitOne _ m
  have all (z) : z ∈ sweep Q y := by
    obtain ⟨q,mq,a,u,rfl⟩ := p.cover F m z
    obtain ⟨b,hb,e⟩ := t ⟨a,mem_sup_left u,rfl⟩
    rw [← e,(mem_fixingSubgroup_iff _).mp hb.2 y (sweep_self _ _)]
    exact ⟨q,mq,rfl⟩
  exact fun x z => sweep_between (all x) (all z)
end Selected
end Blocks
end
end PSV
