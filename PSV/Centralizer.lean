module

public import PSV.Edge
public import PSV.TwoLists

/-!
# First centralizer inclusion of Lemma 2.1
We only need a transporter taking x to y, not a reversal of the edge.
-/
@[expose] public section

namespace PSV
open SimpleGraph MulAction Subgroup
universe u v
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : ℕ} {x y : V} {A : Subgroup G}

/-- Pull an element of the ball kernel at g • x back to x. -/
theorem pull_ball [A.Normal] (p : Preserves Γ G) (r : ℕ) (g z : G)
    (hz : z ∈ ballKernel Γ A (g • x) r) : g⁻¹ * z * g ∈ ballKernel Γ A x r := by
  refine ⟨Subgroup.Normal.conj_mem' (inferInstance : A.Normal) _ hz.1 _, ?_⟩
  apply (mem_fixingSubgroup_iff G).mpr
  intro w hw
  have eq : Γ.dist (g • x) (g • w) = Γ.dist x w :=
    SimpleGraph.Iso.dist_eq (⟨MulAction.toPerm g, fun {_ _} => (p g _ _).symm⟩ : Γ ≃g Γ) x w
  have fix := (mem_fixingSubgroup_iff G).mp hz.2 (g • w) (eq.trans_le hw)
  rw [mul_smul, mul_smul, fix, inv_smul_smul]

/-- The part of the centralizer C_E(K) inside E = Aₓᵧ lies in K = B₁(x)
when the common edge kernel is nontrivial. -/
theorem edge_centralizer [A.Normal] [FaithfulSMul G V] [IsPretransitive G V]
    (hc : Γ.Connected) {p : Preserves Γ G} (pair : LocalPair p A d) (edge : Γ.Adj x y)
    (live : ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1 ≠ ⊥) :
    arcGroup A x y ⊓ centralizer (ballKernel Γ A x 1 : Set G) ≤ ballKernel Γ A x 1 := by
  intro a ha
  have ax := mem_stabilizer_iff.mp ha.1.2.1
  have ay := mem_stabilizer_iff.mp ha.1.2.2
  obtain ⟨e, rel⟩ := pair x
  let k : stabilizer G x := ⟨a, mem_stabilizer_iff.mpr ax⟩
  have mem : starHom p x e k ∈ (A.subgroupOf (stabilizer G x)).map (starHom p x e) :=
    Subgroup.mem_map.mpr ⟨k, ha.1.1, rfl⟩
  have fix : starHom p x e k (e ⟨y,edge⟩) = e ⟨y,edge⟩ := by
    rw [starHom_apply]
    exact congrArg e (Subtype.ext ay)
  by_cases triv : starHom p x e k = 1
  · refine ⟨ha.1.1, (mem_fixingSubgroup_iff G).mpr ?_⟩
    intro w hw
    change Γ.dist x w ≤ 1 at hw
    by_cases zero : Γ.dist x w = 0
    · rw [← hc.dist_eq_zero_iff.mp zero]
      exact ax
    have h := starHom_apply p x e k ⟨w, dist_eq_one_iff_adj.mp (by omega)⟩
    rw [triv, Equiv.Perm.one_apply] at h
    exact congrArg Subtype.val (e.injective h.symm)
  obtain ⟨S, _, conjS, trans⟩ := lift_list p e rel k mem triv fix
  let D := ballKernel Γ A x 1 ⊓ ballKernel Γ A y 1
  let N := normalizer (D : Set G)
  have both (g : G) (hg : g • x = x ∨ g • x = y) : g * a * g⁻¹ ∈ N := by
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    intro z hz
    have atImage : z ∈ ballKernel Γ A (g • x) 1 := by
      rcases hg with h | h
      · rw [h]; exact hz.1
      · rw [h]; exact hz.2
    have eq := mem_centralizer_iff.mp ha.2 _ (pull_ball p 1 g z atImage)
    have tr := congrArg (fun b => g * b * g⁻¹) eq
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using tr
  have tx : StarTransitiveAt Γ N x := by
    apply trans
    intro s hs
    obtain ⟨g, rfl⟩ := conjS s hs
    exact both g.val (.inl (mem_stabilizer_iff.mp g.property))
  obtain ⟨t, ht⟩ := exists_smul_eq G x y
  have ty : StarTransitiveAt Γ N y := by
    let M := N.comap (MulAut.conj t).toMonoidHom
    have inc : (S : Set G) ⊆ M := by
      intro s hs
      obtain ⟨g, rfl⟩ := conjS s hs
      change t * (g.val * a * g.val⁻¹) * t⁻¹ ∈ N
      have image : (t * g.val) • x = y := by
        rw [mul_smul, mem_stabilizer_iff.mp g.property, ht]
      simpa only [mul_inv_rev, mul_assoc] using both _ (.inr image)
    intro u w hu hw
    have back (b : V) (hb : Γ.Adj y b) : Γ.Adj x (t⁻¹ • b) := by
      apply (p t _ _).mpr
      rwa [smul_inv_smul, ht]
    obtain ⟨b, hb, bx, bw⟩ := trans M inc _ _ (back u hu) (back w hw)
    refine ⟨t * b * t⁻¹, hb, ?_, ?_⟩
    · rw [← ht, mul_smul, mul_smul, inv_smul_smul, bx]
    · rw [mul_smul, mul_smul, bw, smul_inv_smul]
  have sub : D ≤ stabilizer G x ⊓ stabilizer G y := by
    intro z hz
    exact ⟨mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff G).mp hz.1.2 x (by simp)),
      mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff G).mp hz.2.2 y (by simp))⟩
  exact (live (propagation hc p edge D sub tx ty)).elim

end PSV
