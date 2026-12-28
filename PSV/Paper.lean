module

public import PSV.SectionTwelve
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Statements in the numbering of the arXiv manuscript

The two local actions are initially given at one vertex. We transport
both by the same bijection of stars. The paper acts on the right, whereas
all actions here are on the left.
-/
@[expose] public section

namespace PSV.Paper
open SimpleGraph MulAction Subgroup
universe u v
noncomputable section
variable {d : ℕ} {V : Type u} {G : Type v} [Group G] [MulAction G V]
  {Γ : SimpleGraph V} {x : V} {L : Subgroup (Equiv.Perm (Fin d))}

/-- Transport the star at x by g. -/
def move (p : Preserves Γ G) (x : V) (g : G) :
    Γ.neighborSet x ≃ Γ.neighborSet (g • x) where
  toFun y := ⟨g • y.val, (p g _ _).mp y.property⟩
  invFun z := ⟨g⁻¹ • z.val, (p g _ _).mpr (by rw [smul_inv_smul]; exact z.property)⟩
  left_inv y := Subtype.ext (inv_smul_smul g y.val)
  right_inv y := Subtype.ext (smul_inv_smul g y.val)

lemma same_perm (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d) (g : G)
    (a : stabilizer G x) (b : stabilizer G (g • x)) (h : b.val * g = g * a.val) :
    starHom p (g • x) ((move p x g).symm.trans e) b = starHom p x e a := by
  apply Equiv.Perm.ext
  intro i
  obtain ⟨y,rfl⟩ := e.surjective i
  have t := starHom_apply p _ ((move p x g).symm.trans e) b (move p x g y)
  rw [Equiv.trans_apply,Equiv.symm_apply_apply] at t
  rw [t,starHom_apply,Equiv.trans_apply]
  apply congrArg e
  apply Subtype.ext
  change g⁻¹ • b.val • g • y.val = a.val • y.val
  rw [← mul_smul b.val,h,mul_smul,inv_smul_smul]

lemma image_eq (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d) (g : G)
    (A : Subgroup G) (n : A.Normal) :
    (A.subgroupOf (stabilizer G (g • x))).map (starHom p _ ((move p x g).symm.trans e)) =
      (A.subgroupOf (stabilizer G x)).map (starHom p _ e) := by
  apply le_antisymm
  · rintro _ ⟨b,h,rfl⟩
    let a : stabilizer G x := ⟨g⁻¹ * b.val * g,mem_stabilizer_iff.mpr (by
      rw [mul_smul,mul_smul,mem_stabilizer_iff.mp b.property,inv_smul_smul])⟩
    have t : a.val ∈ A := by
      simpa only [inv_inv] using n.conj_mem b.val h g⁻¹
    exact ⟨a,t,(same_perm p e g a b (by
      change b.val * g = g * (g⁻¹ * b.val * g)
      rw [← mul_assoc g, mul_inv_cancel_left])).symm⟩
  rintro _ ⟨a,h,rfl⟩
  let b : stabilizer G (g • x) := ⟨g * a.val * g⁻¹,mem_stabilizer_iff.mpr (by
    rw [mul_smul,inv_smul_smul,mul_smul,mem_stabilizer_iff.mp a.property])⟩
  exact ⟨b,n.conj_mem a.val h g,same_perm p e g a b (inv_mul_cancel_right _ _)⟩

lemma all_stars [IsPretransitive G V] (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d)
    (A : Subgroup G) (n : A.Normal) (h : Relative (starHom p x e).range
      ((A.subgroupOf (stabilizer G x)).map (starHom p x e))) : LocalPair p A d := by
  intro y
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  refine ⟨(move p x g).symm.trans e,?_⟩
  have full := image_eq p e g ⊤ inferInstance
  simp only [top_subgroupOf,Subgroup.map_top] at full
  rwa [image_eq p e g A n,full]

lemma finite_stars [IsPretransitive G V] (h : Finite (stabilizer G x)) (y : V) :
    Finite (stabilizer G y) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Finite.of_surjective (fun a : stabilizer G x =>
      (⟨MulAut.conj g a.val,⟨a.val,a.property,rfl⟩⟩ : (stabilizer G x).map (MulAut.conj g).toMonoidHom))
    (by rintro ⟨_,a,m,rfl⟩; exact ⟨⟨a,m⟩,rfl⟩)

/-- In a permutation group, the only normal subgroup acting trivially is 1. -/
lemma quasi_semi (q : IsQuasiPreprimitive L (Fin d)) : Semiprimitive L := by
  constructor
  · intro i j
    obtain ⟨a,h⟩ := exists_smul_eq L i j
    exact ⟨a.val,a.property,h⟩
  intro D h n
  let M := D.subgroupOf L
  let _ : M.Normal := ⟨fun a m g => n g.val g.property a.val m⟩
  by_cases f : fixedPoints M (Fin d) = Set.univ
  · right
    intro a m _ _
    apply Equiv.Perm.ext
    intro i
    have u : i ∈ fixedPoints M (Fin d) := f.symm ▸ Set.mem_univ _
    exact mem_fixedPoints.mp u ⟨⟨a,h m⟩,m⟩
  left
  let _ : IsPretransitive M (Fin d) := IsQuasiPreprimitive.isPretransitive_of_normal f
  intro i j
  obtain ⟨a,t⟩ := exists_smul_eq M i j
  exact ⟨a.val.val,a.property,t⟩

/-- Theorem 1.3. The relative condition is imposed at the chosen vertex only.
The positive bound is chosen before the graph and its group. -/
theorem relative (d h : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ b : ℕ, 0 < b ∧
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → (∀ y : V, Finite (stabilizer G y)) →
      ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ h →
      ∀ (x : V) (e : Γ.neighborSet x ≃ Fin d),
      Relative (starHom p x e).range ((A.subgroupOf (stabilizer G x)).map (starHom p x e)) →
      Nat.card (stabilizer G x) ≤ b := by
  obtain ⟨b,t⟩ := relative_bound.{u,v} d h hd hh
  refine ⟨b+1,Nat.succ_pos _,?_⟩
  intro W K _ _ _ _ Δ c f p A n k l x e r
  exact Nat.le_succ_of_le (t W K Δ c f p A n k l (all_stars p e A n r) x)

/-- Corollary 1.2. The same function works for the quasiprimitive
and primitive cases, including infinite graphs with finite stabilisers. -/
theorem weiss_praeger :
    ∃ f : ℕ → ℕ, ∀ d : ℕ, 0 < d →
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
      [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V),
      Γ.Connected → ∀ (p : Preserves Γ G) (x : V), Finite (stabilizer G x) →
      ∀ e : Γ.neighborSet x ≃ Fin d,
      (IsQuasiPreprimitive (starHom p x e).range (Fin d) ∨
       IsPreprimitive (starHom p x e).range (Fin d)) →
      Nat.card (stabilizer G x) ≤ f d := by
  let f : ℕ → ℕ := fun d => if hd : 0 < d then
    (relative.{u,v} d 1 hd Nat.one_pos).choose else 0
  refine ⟨f,?_⟩
  intro k hk W K _ _ _ _ Δ c p y m e cond
  have semi : Semiprimitive (starHom p y e).range := by
    rcases cond with q | q
    · exact quasi_semi q
    exact quasi_semi inferInstance
  simp only [f,dite_eq_left hk]
  apply (relative.{u,v} k 1 hk Nat.one_pos).choose_spec.2 W K Δ c
    (finite_stars m) p ⊤ inferInstance inferInstance (by rw [Subgroup.index_top]) y e
  rwa [Subgroup.top_subgroupOf,Subgroup.map_top,relative_self]

end
end PSV.Paper

