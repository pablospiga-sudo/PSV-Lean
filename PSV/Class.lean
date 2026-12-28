module

public import PSV.Prime

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 800000
universe u v
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}

noncomputable def cl (H : Subgroup G) (a : G) : ℕ := (centralizer ({a} : Set G)).relIndex H

lemma cj_cent (g : G) (H : Subgroup G) :
    cj g (centralizer (H : Set G)) ≤ centralizer (cj g H : Set G) :=
  map_centralizer_le_centralizer_image _ _

lemma cl_cj (g a : G) (H : Subgroup G) : cl (cj g H) (g*a*g⁻¹) = cl H a := by
  let f := MulAut.conj g
  have E : cj g (centralizer ({a} : Set G)) = centralizer ({g*a*g⁻¹} : Set G) := by
    ext z
    change z ∈ (centralizer ({a} : Set G)).map f.toMonoidHom ↔ z ∈ centralizer ({f a} : Set G)
    rw [mem_map_equiv,mem_centralizer_singleton_iff,mem_centralizer_singleton_iff]
    exact ⟨fun h => by simpa using h.map f,fun h => by simpa using h.map f.symm⟩
  unfold cl
  rw [← E]
  exact relIndex_map_map_of_injective _ _ (f := f.toMonoidHom) f.injective

lemma cj_stab (g : G) (x : V) : cj g (stabilizer G x) = stabilizer G (g • x) := by
  ext a
  unfold cj
  rw [mem_map_equiv,mem_stabilizer_iff,mem_stabilizer_iff]
  change (g⁻¹*a*g) • x = x ↔ _
  rw [mul_smul,mul_smul,inv_smul_eq_iff]

lemma card_cj (g : G) (H : Subgroup G) : Nat.card (cj g H) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv).symm

lemma ri_ne {K H : Subgroup G} [Finite H] : K.relIndex H ≠ 0 := by
  intro h
  have t := relIndex_mul_card K H
  rw [h,zero_mul] at t
  exact Nat.card_pos.ne' t.symm

lemma triangle (H E K : Subgroup G) [Finite H] [Finite E] :
    K.relIndex H ≤ E.relIndex H * K.relIndex E := by
  apply (relIndex_le_of_le_left (show K ⊓ E ≤ K from inf_le_left) ri_ne).trans
  rw [← relIndex_inf_mul_relIndex,mul_comm]
  exact Nat.mul_le_mul_left _ (relIndex_le_of_le_right inf_le_left ri_ne)

theorem two_lists_at (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d)
    {P₀ : Subgroup (Equiv.Perm (Fin d))} (rel : Relative (starHom p x e).range P₀)
    (a : stabilizer G x) (ha : starHom p x e a ∈ P₀) (ne : starHom p x e a ≠ 1)
    {i : Fin d} (fix : starHom p x e a i = i) (t : G) (ht : t • x = y) :
    ∃ S : Finset G, S.card ≤ 2 * (d - 1) ∧
      (∀ s ∈ S, ∃ g : G, (g • x = x ∨ g • x = y) ∧ g * a.val * g⁻¹ = s) ∧
      ∀ N : Subgroup G, (S : Set G) ⊆ N →
        StarTransitiveAt Γ N x ∧ StarTransitiveAt Γ N y := by
  classical
  obtain ⟨S, size, conjs, moves⟩ := lift_list p e rel a ha ne fix
  let T := S.image (fun s => t * s * t⁻¹)
  have bound : T.card ≤ S.card := Finset.card_image_le
  refine ⟨S ∪ T, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with left | right
    · obtain ⟨g, hg⟩ := conjs s left
      exact ⟨g.val, .inl (mem_stabilizer_iff.mp g.property), hg⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp right
      obtain ⟨g, rfl⟩ := conjs b hb
      exact ⟨t * g.val, .inr (by rw [mul_smul,mem_stabilizer_iff.mp g.property,ht]), by simp only [mul_inv_rev, mul_assoc]⟩
  intro N sub
  refine ⟨moves N (fun _ h => sub (Finset.mem_union.mpr (.inl h))), ?_⟩
  let N' := N.comap (MulAut.conj t).toMonoidHom
  have whole : (S : Set G) ⊆ N' := by
    intro s hs
    change t * s * t⁻¹ ∈ N
    exact sub (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
  have tx := moves N' whole
  subst y
  intro u w hu hw
  have back (z : V) (hz : Γ.Adj (t • x) z) : Γ.Adj x (t⁻¹ • z) := by
    apply (p t _ _).mpr
    rwa [smul_inv_smul]
  obtain ⟨k, hk, kx, kw⟩ := tx _ _ (back u hu) (back w hw)
  refine ⟨t * k * t⁻¹, hk, ?_, ?_⟩
  · rw [mul_smul, mul_smul, inv_smul_smul, kx]
  · rw [mul_smul, mul_smul, kw, smul_inv_smul]


namespace Data
variable (D : Data Γ A d)
include D

theorem list_bound [FaithfulSMul G V] [IsPretransitive G V] [Finite H]
    {a : G} (e : Γ.Adj x y) (he : a ∈ arcGroup A x y) (ns : a ∉ ballKernel Γ A x 1)
    (sub : H ≤ stabilizer G x ⊓ stabilizer G y) {m : ℕ} (hm : 1 ≤ m)
    (small : ∀ g : G, g • x = x ∨ g • x = y → cl H (g*a*g⁻¹) ≤ m) :
    Nat.card H ≤ m ^ (2*(d-1)) := by
  classical
  obtain ⟨l,rel⟩ := D.pair x
  let k : stabilizer G x := ⟨a,he.2.1⟩
  have mem : starHom D.act x l k ∈ (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) :=
    Subgroup.mem_map.mpr ⟨k, he.1, rfl⟩
  have fix : starHom D.act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext (mem_stabilizer_iff.mp he.2.2))
  obtain ⟨t,ht⟩ := exists_smul_eq G x y
  obtain ⟨S,sz,C,T⟩ := two_lists_at D.act l rel k mem (D.star_ne he ns l) fix t ht
  let F (b : S) := centralizer ({b.val} : Set G)
  have trivial : (⨅ b : S, F b) ⊓ H = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    refine mem_bot.mpr (trivial_of_commuting D.conn D.act e S T z
      (mem_stabilizer_iff.mp (sub hz.2).1) (mem_stabilizer_iff.mp (sub hz.2).2) ?_)
    exact fun b hb => (mem_centralizer_singleton_iff.mp ((iInf_le F ⟨b,hb⟩) hz.1)).symm
  have eq := relIndex_mul_card (⨅ b : S, F b) H
  rw [trivial,card_bot,mul_one] at eq
  rw [← eq]
  apply (relIndex_iInf_le F).trans
  calc
    _ ≤ ∏ _b : S, m := by
      apply Finset.prod_le_prod
      intro b _
      obtain ⟨g,hg,h⟩ := C b.val b.property
      change cl H b.val ≤ m
      rw [← h]
      exact small g hg
    _ ≤ _ := by simpa using Nat.pow_le_pow_right hm sz

end Data
end PSV
