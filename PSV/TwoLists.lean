module

public import PSV.Graph
public import PSV.Lists

/-!
# Lifting the lists from the local action to the original graph group

The proof never asks for a splitting of the local homomorphism. First lift
each conjugator separately, then conjugate the given a by that lift.
-/
@[expose] public section

namespace PSV
open SimpleGraph MulAction Subgroup
universe u v
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : ℕ} {x y : V}

/-- The list lies in the actual vertex stabilizer. Every subgroup of G
containing it acts transitively on the star via its stabilizer at x. -/
theorem lift_list (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d)
    {P₀ : Subgroup (Equiv.Perm (Fin d))} (rel : Relative (starHom p x e).range P₀)
    (a : stabilizer G x) (ha : starHom p x e a ∈ P₀) (ne : starHom p x e a ≠ 1)
    {i : Fin d} (fix : starHom p x e a i = i) :
    ∃ S : Finset G, S.card ≤ d - 1 ∧
      (∀ s ∈ S, ∃ g : stabilizer G x, g.val * a.val * g.val⁻¹ = s) ∧
      ∀ N : Subgroup G, (S : Set G) ⊆ N → StarTransitiveAt Γ N x := by
  classical
  let f := starHom p x e
  obtain ⟨B, conjB, small, trans⟩ := short_conjugate_list rel ha ne fix
  have lifts (b : B) : ∃ g : stabilizer G x, f (g * a * g⁻¹) = b.val := by
    obtain ⟨w, hw, hw'⟩ := conjB b.val b.property
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hw
    exact ⟨g, by rw [map_mul, map_mul, map_inv]; exact hw'⟩
  choose g lift using lifts
  let s (b : B) := g b * a * (g b)⁻¹
  let S := B.attach.image (fun b => (s b).val)
  have size : S.card ≤ d - 1 := Finset.card_image_le.trans (by rwa [Finset.card_attach])
  refine ⟨S, size, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨g b, rfl⟩
  intro N hN u w hu hw
  have le : closure (B : Set (Equiv.Perm (Fin d))) ≤ (N.subgroupOf (stabilizer G x)).map f := by
    apply (Subgroup.closure_le _).mpr
    intro b hb
    let j : B := ⟨b,hb⟩
    refine Subgroup.mem_map.mpr ⟨s j, ?_, lift j⟩
    exact hN (Finset.mem_image.mpr ⟨j, B.mem_attach j, rfl⟩)
  obtain ⟨b, hb, act⟩ := trans (e ⟨u,hu⟩) (e ⟨w,hw⟩)
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp (le hb)
  change starHom p x e k (e ⟨u,hu⟩) = e ⟨w,hw⟩ at act
  rw [starHom_apply] at act
  exact ⟨k.val, hk, mem_stabilizer_iff.mp k.property, congrArg Subtype.val (e.injective act)⟩

/-- Two lists, combined into a set so that repeated conjugates cost only once.
Take t to be any element carrying x to y. -/
theorem two_lists (p : Preserves Γ G) (e : Γ.neighborSet x ≃ Fin d)
    {P₀ : Subgroup (Equiv.Perm (Fin d))} (rel : Relative (starHom p x e).range P₀)
    (a : stabilizer G x) (ha : starHom p x e a ∈ P₀) (ne : starHom p x e a ≠ 1)
    {i : Fin d} (fix : starHom p x e a i = i) (t : G) (ht : t • x = y) :
    ∃ S : Finset G, S.card ≤ 2 * (d - 1) ∧
      (∀ s ∈ S, ∃ g : G, g * a.val * g⁻¹ = s) ∧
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
      exact ⟨g.val, hg⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp right
      obtain ⟨g, rfl⟩ := conjs b hb
      exact ⟨t * g.val, by simp only [mul_inv_rev, mul_assoc]⟩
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

/-- An element fixing the arc and commuting with the two lists is trivial. -/
theorem trivial_of_commuting [FaithfulSMul G V]
    (hc : Γ.Connected) (p : Preserves Γ G) (edge : Γ.Adj x y)
    (S : Finset G) (move : ∀ N : Subgroup G, (S : Set G) ⊆ N →
        StarTransitiveAt Γ N x ∧ StarTransitiveAt Γ N y)
    (z : G) (zx : z • x = x) (zy : z • y = y)
    (comm : ∀ s ∈ S, Commute s z) : z = 1 := by
  have norm : (S : Set G) ⊆ normalizer (zpowers z : Set G) := by
    intro s hs
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    intro h hh
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hh
    exact ((comm s hs).zpow_right n).symm
  have fixes : zpowers z ≤ stabilizer G x ⊓ stabilizer G y :=
    zpowers_le.mpr ⟨mem_stabilizer_iff.mpr zx, mem_stabilizer_iff.mpr zy⟩
  exact zpowers_eq_bot.mp (propagation hc p edge _ fixes (move _ norm).1 (move _ norm).2)

/-- Paper formulation. The point fixer a acts nontrivially at x, belongs to A,
and fixes some neighbour u, which can differ from the second endpoint y.
The list consists of conjugates in G of a itself. -/
theorem two_list_test [FaithfulSMul G V] [IsPretransitive G V]
    (hc : Γ.Connected) {p : Preserves Γ G} {A : Subgroup G} (pair : LocalPair p A d)
    (edge : Γ.Adj x y) (a : G) (ha : a ∈ A) (ax : a • x = x)
    {u w : V} (hu : Γ.Adj x u) (au : a • u = u) (hw : Γ.Adj x w) (aw : a • w ≠ w) :
    ∃ S : Finset G, S.card ≤ 2 * (d - 1) ∧
      (∀ s ∈ S, ∃ g : G, g * a * g⁻¹ = s) ∧
      ∀ z : G, z • x = x → z • y = y → (∀ s ∈ S, Commute s z) → z = 1 := by
  obtain ⟨e, rel⟩ := pair x
  let k : stabilizer G x := ⟨a, mem_stabilizer_iff.mpr ax⟩
  have ha' : starHom p x e k ∈ (A.subgroupOf (stabilizer G x)).map (starHom p x e) :=
    Subgroup.mem_map.mpr ⟨k, ha, rfl⟩
  have ne : starHom p x e k ≠ 1 := by
    intro triv
    have h := starHom_apply p x e k ⟨w, hw⟩
    rw [triv, Equiv.Perm.one_apply] at h
    exact aw (congrArg Subtype.val (e.injective h.symm))
  have fix : starHom p x e k (e ⟨u,hu⟩) = e ⟨u,hu⟩ := by
    rw [starHom_apply]
    exact congrArg e (Subtype.ext au)
  obtain ⟨t, ht⟩ := exists_smul_eq G x y
  obtain ⟨S, size, conjs, moves⟩ := two_lists p e rel k ha' ne fix t ht
  exact ⟨S, size, conjs, trivial_of_commuting hc p edge S moves⟩

end PSV
