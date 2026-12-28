module

public import PSV.Smaller
public import PSV.Maps
public import PSV.Indices

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def door (a : LC S.Bar) (x y : Node d) : Subgroup S.H where
  carrier := {g | g ∈ S.holder a ∧ (g • x = x ∧ g • y = y ∨ g • x = y ∧ g • y = x)}
  one_mem' := ⟨one_mem _,.inl ⟨one_smul _ _,one_smul _ _⟩⟩
  mul_mem' := by
    rintro g k ⟨m,h⟩ ⟨n,j⟩
    refine ⟨mul_mem m n,?_⟩
    rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rcases j with ⟨s,t⟩|⟨s,t⟩ <;> simp [mul_smul,s,t,p,q]
  inv_mem' := by
    rintro g ⟨m,h⟩
    exact ⟨inv_mem m,by simp only [inv_smul_eq_iff];exact h.imp (fun j => ⟨j.1.symm,j.2.symm⟩) (fun j => ⟨j.2.symm,j.1.symm⟩)⟩

def localKer (a : LC S.Bar) (x y : Node d) (C : Subgroup S.H) :=
  let X := S.piece a x y C
  C ⊔ (X ⊓ fixingSubgroup S.H (sweep X y))

namespace Chosen
variable {S} {a : LC S.Bar} {C : Subgroup S.H} {r g : S.H}
variable (p : S.Chosen a (root d) y C) (m : S.Atom a) (e : (tree d).Adj (root d) y)
variable (t : r ∈ S.holder a) (l : r • root d = y) (b : r • y = root d)
local notation "o" => root d
local notation "X₁" => S.piece a (root d) y C
local notation "T₁" => S.pin a (root d) y
local notation "E₁" => S.door a (root d) y
local notation "W₁" => S.localKer a (root d) y C
local notation "B₁" => W₁ ⊓ cj r W₁

lemma pin_sub : T₁ ≤ E₁ :=
  fun _ h => ⟨h.1.1,.inl ⟨mem_stabilizer_iff.mp h.1.2,mem_stabilizer_iff.mp h.2⟩⟩

include t l b
lemma reversed : r ∈ E₁ := ⟨t,.inr ⟨l,b⟩⟩
lemma square : r*r ∈ T₁ := ⟨⟨mul_mem t t,mem_stabilizer_iff.mpr (by rw [mul_smul,l,b])⟩,
  mem_stabilizer_iff.mpr (by rw [mul_smul,b,l])⟩

lemma pin_conj : cj r T₁ = T₁ := by
  unfold pin baseFix K
  rw [cj_inf,cj_inf,cj_id (le_normalizer t),cj_stab,cj_stab,l,b,inf_right_comm]

lemma two (h : g ∈ E₁) : g ∈ T₁ ∨ r⁻¹*g ∈ T₁ := by
  rcases h with ⟨u,⟨j,k⟩|⟨j,k⟩⟩
  · exact .inl ⟨⟨u,mem_stabilizer_iff.mpr j⟩,mem_stabilizer_iff.mpr k⟩
  exact .inr ⟨⟨(S.holder a).mul_mem ((S.holder a).inv_mem t) u,mem_stabilizer_iff.mpr
    (by rw [mul_smul,j,inv_smul_eq_iff,l])⟩,mem_stabilizer_iff.mpr (by rw [mul_smul,k,inv_smul_eq_iff,b])⟩

include e in
lemma two_index : (T₁).relIndex E₁ = 2 := by
  let L := (T₁).subgroupOf E₁
  let s : E₁ := ⟨r,reversed t l b⟩
  have n : (↑(1 : E₁) : E₁ ⧸ L) ≠ ↑s := by
    intro w
    have j : s ∈ L := by simpa using QuotientGroup.eq.mp w
    exact e.ne ((mem_stabilizer_iff.mp (show r ∈ T₁ from j).1.2).symm.trans l)
  have f : (Set.univ : Set (E₁ ⧸ L)) = {↑(1 : E₁),↑s} := by
    symm
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
    rcases two t l b g.property with h|h
    · exact Or.inl (QuotientGroup.eq.mpr (by rw [inv_one,one_mul];exact (show g ∈ L from h)) |>.symm)
    exact Or.inr (QuotientGroup.eq.mpr (show s⁻¹*g ∈ L from h)).symm
  change Nat.card (E₁ ⧸ L) = 2
  rw [← Set.ncard_univ,f,Set.ncard_pair n]

omit t l b
include p
lemma local_normal : Inside X₁ W₁ := by
  refine ⟨sup_le p.cn.1 inf_le_left,fun g h => norm_sup (p.cn.2 h)
    (norm_inf (le_normalizer h) (norm_fix h y))⟩

lemma local_act (h : g ∈ W₁) : ∃ k ∈ C, ∀ z ∈ sweep X₁ y, g • z = k • z := by
  obtain ⟨k,j,w,f,rfl⟩ := factor_left (inf_le_left.trans p.cn.2) h
  exact ⟨k,j,fun z hz => by rw [mul_smul,(mem_fixingSubgroup_iff _).mp f.2 z hz]⟩

include t l b

omit t b in
lemma cut_in : B₁ ≤ T₁ := by
  rw [← p.at_pin]
  exact inf_le_inf p.local_normal.1 ((cj_mono r (p.local_normal.1.trans
    (p.up.trans inf_le_right))).trans_eq ((cj_stab r o).trans (by rw [l])))

lemma cut_normal : Inside E₁ B₁ := by
  have n : T₁ ≤ normalizer (W₁ : Set S.H) := le_sup_right.trans p.local_normal.2
  have s : T₁ ≤ normalizer (cj r W₁ : Set S.H) := by
    intro g h
    rw [← pin_conj t l b] at h
    obtain ⟨k,m,rfl⟩ := h
    exact norm_conj r (n m)
  have u : T₁ ≤ normalizer (B₁ : Set S.H) := fun _ h => norm_inf (n h) (s h)
  have v : r ∈ normalizer (B₁ : Set S.H) := (norm_iff (A := B₁)).mpr (by
    rw [cj_inf,← cj_mul r r,cj_id (n (square t l b)),inf_comm])
  refine ⟨(p.cut_in l).trans pin_sub,fun g h => ?_⟩
  rcases two t l b h with k|k
  · exact u k
  simpa using mul_mem v (u k)

lemma cut_arm : C ⊓ S.K y ≤ B₁ := by
  have z : cj r (S.arm a o y) = S.arm a o y := by
    unfold arm branch K
    rw [cj_inf,cj_inf,cj_id (S.wing_norm a t),cj_stab,cj_stab,l,b,inf_right_comm]
  rw [p.at_arm]
  exact le_inf (p.low.trans le_sup_left) (z.ge.trans (cj_mono r (p.low.trans le_sup_left)))
end Chosen

end Series
end
end PSV
