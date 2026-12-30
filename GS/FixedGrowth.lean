module

public import GS.Invariants

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

lemma intersection_power {G : Type u} [Group G] {Y : Subgroup G} [Finite Y]
    {b k : ℕ} (T : Fin (b+1) → Subgroup G) (l : ∀ i, T i ≤ Y)
    (e : ∀ i, Nat.card (T i) = k) (t : (⨅ i, T i) = ⊥) :
    k^(b+1) ≤ Nat.card Y ^ b := by
  have p := relIndex_mul_card (⨅ i, T i) Y
  rw [show (⨅ i, T i) ⊓ Y = ⊥ by rw [t,bot_inf_eq],card_bot,mul_one] at p
  have r : Nat.card Y ≤ ∏ i, (T i).relIndex Y := p.ge.trans (relIndex_iInf_le T)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := Y))
  calc
    _ ≤ (∏ i, (T i).relIndex Y) * k^(b+1) := Nat.mul_le_mul_right _ r
    _ = ∏ i, ((T i).relIndex Y * k) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = ∏ _i : Fin (b+1), Nat.card Y := by
      apply Finset.prod_congr rfl
      intro i _
      have d := relIndex_mul_card (T i) Y
      rwa [inf_of_le_left (l i),e] at d
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ']

namespace Series
variable {d : Degrees} {h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def sliceFixed (A : Subgroup S.HH) (t : ℕ) :=
  S.invariants A ⊓ (S.F (root d) t).subgroupOf S.D
variable {A B : Subgroup S.HH} {t : ℕ} {z : S.D}
lemma slice_mem : z ∈ S.sliceFixed A t ↔ z ∈ S.invariants A ∧ z.val ∈ S.F (root d) t := Iff.rfl

def countFixed (A : Subgroup S.HH) (t : ℕ) := Nat.card (S.sliceFixed A t)

def inclFixed (A : Subgroup S.HH) (t : ℕ) (u : S.sliceFixed A t) : S.F (root d) t :=
  ⟨u.val.val,u.property.2⟩
lemma inclFixed_inj : Function.Injective (S.inclFixed A t) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun q : S.F (root d) t => q.val) h))

instance slice_fin (A : Subgroup S.HH) (t : ℕ) : Finite (S.sliceFixed A t) :=
  Finite.of_injective _ S.inclFixed_inj

lemma fixed_bound (A : Subgroup S.HH) (t : ℕ) : S.countFixed A t ≤ 2^(constant (cap d) h * (t+1)) :=
  (Nat.card_le_card_of_injective _ S.inclFixed_inj).trans (S.retained_size _ _)

lemma fixed_step (no : S.Incompatible) (p : S.Substantial A) :
    ∃ B, S.Substantial B ∧ ∃ c : ℕ, ∀ t,
      S.countFixed A t ^ (cost (cap d)+1) ≤ S.countFixed B (t+c) ^ (cost (cap d)) := by
  obtain ⟨g,f⟩ := S.conjugators p
  obtain ⟨B,h,l⟩ := p.many no g
  let dis := fun i => (tree d).dist (root d) ((g i).val.1 (root d))
  obtain ⟨k,w⟩ := (Set.finite_range dis).bddAbove
  refine ⟨B,h,k,fun t => ?_⟩
  let T (i) := (S.sliceFixed A t).map (S.rot (g i)).toMonoidHom
  apply intersection_power T _ (fun i => Subgroup.card_map_of_injective (S.rot (g i)).injective)
  · apply eq_bot_iff.mpr
    intro z m
    apply Subgroup.mem_bot.mpr
    apply f
    intro i
    obtain ⟨u,mu,rfl⟩ := (iInf_le T i) m
    exact S.rotate_fixed _ mu.1 le_rfl
  intro i
  rintro _ ⟨z,m,rfl⟩
  have r := (S.act_named (g i).property (root d) t z).1.mp (S.slice_mem.mp m).2
  exact S.slice_mem.mpr ⟨S.rotate_fixed _ m.1 (l i), S.F_le (by
    rw [add_comm t k];exact Nat.add_le_add_right (show dis i ≤ k from w (Set.mem_range_self i)) _) r⟩

theorem fixed_iterate (no : S.Incompatible) (n : ℕ) (p : S.Substantial A) :
    ∃ s, ∀ t, S.countFixed A t ^ ((cost (cap d)+1)^n) ≤
      (2^(constant (cap d) h * (t+s))) ^ ((cost (cap d))^n) := by
  induction n generalizing A with
  | zero => exact ⟨1,fun t => by simpa using S.fixed_bound A t⟩
  | succ n ih =>
    obtain ⟨B,m,c,w⟩ := S.fixed_step no p
    obtain ⟨s,j⟩ := ih m
    refine ⟨c+s,fun t => ?_⟩
    rw [pow_succ' (cost (cap d)+1),pow_mul (S.countFixed A t),pow_succ (cost (cap d)),
      pow_mul (2^(constant (cap d) h * (t+(c+s)))),← add_assoc]
    apply (Nat.pow_le_pow_left (w t) ((cost (cap d)+1)^n)).trans
    rw [← pow_mul,Nat.mul_comm (cost (cap d)),pow_mul]
    exact Nat.pow_le_pow_left (j _) _
end Series

end
end GS
