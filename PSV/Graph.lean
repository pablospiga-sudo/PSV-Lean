module

public import PSV.Statements

/-!
# Propagation at one edge and the regular case

In the propagation lemma it suffices to find enough elements in the normalizer
of D at each end. The whole vertex stabilizers need not normalize D.
-/
@[expose] public section

namespace PSV
open SimpleGraph MulAction Subgroup
universe u v
variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
variable {d : ℕ} {x y : V} {L : Subgroup (Equiv.Perm (Fin d))}

/-- Move between any two neighbours by an element of N fixing the centre. -/
def StarTransitiveAt (Γ : SimpleGraph V) (N : Subgroup G) (x : V) : Prop :=
  ∀ y z, Γ.Adj x y → Γ.Adj x z → ∃ g ∈ N, g • x = x ∧ g • y = z

/-- Local transitivity at b transports to g • b. -/
theorem move_star (p : Preserves Γ G) {N : Subgroup G} {g : G} (hg : g ∈ N)
    (t : StarTransitiveAt Γ N y) : StarTransitiveAt Γ N (g • y) := by
  intro u w hu hw
  have move (v : V) (h : Γ.Adj (g • y) v) : Γ.Adj y (g⁻¹ • v) := by
    apply (p g _ _).mpr
    rwa [smul_inv_smul]
  obtain ⟨k, hk, ky, kw⟩ := t _ _ (move _ hu) (move _ hw)
  refine ⟨g * k * g⁻¹, N.mul_mem (N.mul_mem hg hk) (N.inv_mem hg), ?_, ?_⟩
  · rw [mul_smul, mul_smul, inv_smul_smul, ky]
  · rw [mul_smul, mul_smul, kw, smul_inv_smul]

/-- Section 2.2. Two endpoint groups transitive on their stars and normalizing D
suffice, because their elements are in the normalizer used below. -/
theorem propagation [FaithfulSMul G V] (hc : Γ.Connected) (p : Preserves Γ G)
    (e : Γ.Adj x y) (D : Subgroup G) (fix : D ≤ stabilizer G x ⊓ stabilizer G y)
    (tx : StarTransitiveAt Γ (normalizer (D : Set G)) x)
    (ty : StarTransitiveAt Γ (normalizer (D : Set G)) y) : D = ⊥ := by
  let N := normalizer (D : Set G)
  let P (v : V) := D ≤ stabilizer G v ∧ StarTransitiveAt Γ N v
  have step {a b c : V} (ab : Γ.Adj a b) (ac : Γ.Adj a c) (pa : P a) (pb : P b) :
      P c := by
    obtain ⟨g, hg, _, gc⟩ := pa.2 b c ab ac
    subst c
    refine ⟨?_, move_star p hg pb.2⟩
    intro k hk
    have h := mem_stabilizer_iff.mp (pb.1 ((mem_normalizer_iff''.mp hg k).mp hk))
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h
    exact mem_stabilizer_iff.mpr h
  have travel {a b : V} (w : Γ.Walk a b) : ∀ {c}, Γ.Adj a c → P a → P c → P b := by
    induction w with
    | nil => exact fun _ ha _ => ha
    | cons h _ ih => exact fun ha pa pc => ih h.symm (step ha h pa pc) pa
  apply eq_bot_iff.mpr
  intro g hg
  apply mem_bot.mpr
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro z
  obtain ⟨w⟩ := hc x z
  have hz := travel w e ⟨fun _ h => (fix h).1, tx⟩ ⟨fun _ h => (fix h).2, ty⟩
  exact (mem_stabilizer_iff.mp (hz.1 hg)).trans (one_smul G z).symm

/-- If a permutation fixes one neighbour, semiregularity of the image
makes it the identity on the star. This does not yet imply g = 1. -/
theorem fixes_star {p : Preserves Γ G} (loc : Locally p L) (s : Semiregular L)
    {g : G} (gx : g • x = x) (gy : g • y = y) (e : Γ.Adj x y)
    {z : V} (hz : Γ.Adj x z) : g • z = z := by
  obtain ⟨f, hf⟩ := loc x
  let a : stabilizer G x := ⟨g, mem_stabilizer_iff.mpr gx⟩
  have mem : starHom p x f a ∈ L := by
    rw [← hf]
    exact ⟨a, rfl⟩
  have triv : starHom p x f a = 1 := by
    apply s _ mem (f ⟨y,e⟩)
    rw [starHom_apply]
    exact congrArg f (Subtype.ext gy)
  have h := starHom_apply p x f a ⟨z,hz⟩
  rw [triv, Equiv.Perm.one_apply] at h
  exact congrArg Subtype.val (f.injective h.symm)

/-- An arc stabilizer is trivial. Vertex transitivity and finiteness
are not needed here. -/
theorem arc_trivial [FaithfulSMul G V] (hc : Γ.Connected) {p : Preserves Γ G}
    (loc : Locally p L) (s : Semiregular L) (e : Γ.Adj x y) :
    stabilizer G x ⊓ stabilizer G y = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have travel {a b : V} (w : Γ.Walk a b) :
      ∀ {c}, Γ.Adj a c → g • a = a → g • c = c → g • b = b := by
    induction w with
    | nil => exact fun _ ga _ => ga
    | cons h _ ih =>
      exact fun ha ga gc => ih h.symm (fixes_star loc s ga gc ha h) ga
  apply mem_bot.mpr
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro z
  obtain ⟨w⟩ := hc x z
  exact (travel w e (mem_stabilizer_iff.mp hg.1) (mem_stabilizer_iff.mp hg.2)).trans
    (one_smul G z).symm

/-- A closed case of the conjecture, with the explicit arc bound 1. -/
theorem graphRestrictive_of_semiregular (s : Semiregular L) :
    GraphRestrictive.{u,v} L := by
  refine ⟨1, ?_⟩
  intro V G _ _ _ _ _ Γ hc p loc x y e
  rw [arc_trivial hc loc s e]
  simp

/-- Full equivalence for regular permutation groups. -/
theorem psv_regular (t : Transitive L) (s : Semiregular L) :
    GraphRestrictive.{u,v} L ↔ Semiprimitive L :=
  ⟨fun _ => semiprimitive_of_regular t s, fun _ => graphRestrictive_of_semiregular s⟩

end PSV
