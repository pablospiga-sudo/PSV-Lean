module

public import PSV.Support

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [Clean G]

namespace LC
variable {T : Set (LC G)} {a b : LC G}
def Decides (T : Set (LC G)) (x : LC G) := ∀ b ∈ T, x ≤ b ∨ x ≤ bᶜ
def cells (T : Set (LC G)) : Set (LC G) :=
  {a | a ≠ ⊥ ∧ Decides T a ∧ ∀ z, Decides T z → a ⊓ z ≠ ⊥ → z ≤ a}

lemma cell_unique (ha : a ∈ cells T) (hb : b ∈ cells T) (e : a ⊓ b ≠ ⊥) : a = b :=
  le_antisymm (hb.2.2 _ ha.2.1 (by rwa [inf_comm])) (ha.2.2 _ hb.2.1 e)

lemma nonzero_part (n : a ≠ ⊥) (b : LC G) : a ⊓ b ≠ ⊥ ∨ a ⊓ bᶜ ≠ ⊥ := by
  by_contra! h
  exact n (by rw [← split_at a b,h.1,h.2,sup_bot_eq])

lemma cell_cover (f : T.Finite) : ∃ P : Set (LC G), P.Finite ∧ P ⊆ cells T ∧
    ∀ x : LC G, x ≠ ⊥ → ∃ a ∈ P, a ⊓ x ≠ ⊥ := by
  classical
  induction T,f using Set.Finite.induction_on with
  | empty =>
    refine ⟨{⊤} \ {⊥},(Set.finite_singleton _).sdiff,?_,?_⟩
    · rintro _ ⟨e,n⟩
      rw [Set.mem_singleton_iff] at e n
      subst e
      exact ⟨n,by simp [Decides],fun _ _ _ => le_top⟩
    intro x h
    exact ⟨⊤,⟨rfl,fun e => h (eq_bot_iff.mpr (le_top.trans (show ⊤ ≤ (⊥ : LC G) from
      (show (⊤ : LC G) = ⊥ from e).le)))⟩,by simpa⟩
  | @insert b T _ _ ih =>
    obtain ⟨P,p,c,r⟩ := ih
    let halves (a : LC G) := {a ⊓ b,a ⊓ bᶜ} \ ({⊥} : Set (LC G))
    have valid {a v : LC G} (m : a ∈ cells T) (n : a ⊓ v ≠ ⊥)
        (k : v = b ∨ v = bᶜ) : a ⊓ v ∈ cells (insert b T) := by
      refine ⟨n,?_,?_⟩
      · intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl|t
        · exact k.imp (fun e => inf_le_right.trans_eq e) (fun e => inf_le_right.trans_eq e)
        exact (m.2.1 w t).imp (inf_le_left.trans) (inf_le_left.trans)
      intro z hz h
      have u : a ⊓ z ≠ ⊥ := fun e => h (eq_bot_iff.mpr
        ((inf_le_inf_right _ inf_le_left).trans_eq e))
      have l := m.2.2 z (fun _ q => hz _ (Set.mem_insert_of_mem _ q)) u
      refine le_inf l ?_
      have i : ¬ z ≤ vᶜ := fun d => h (eq_bot_iff.mpr
        ((inf_le_inf_right _ inf_le_right).trans_eq ((test _ _).mpr d)))
      rcases k with rfl|rfl
      · exact (hz _ (Set.mem_insert _ _)).resolve_right i
      rw [invol] at i
      exact (hz _ (Set.mem_insert _ _)).resolve_left i
    refine ⟨⋃ a ∈ P, halves a,p.biUnion (fun _ _ => (Set.Finite.insert _ (Set.finite_singleton _)).sdiff),?_,?_⟩
    · intro v h
      obtain ⟨a,m,q,n⟩ := Set.mem_iUnion₂.mp h
      rw [Set.mem_singleton_iff] at n
      rcases q with eq|eq
      · rw [show v = a ⊓ b from eq] at n ⊢
        exact valid (c m) n (.inl rfl)
      · rw [show v = a ⊓ bᶜ from eq] at n ⊢
        exact valid (c m) n (.inr rfl)
    intro x h
    obtain ⟨a,m,n⟩ := r x h
    have result (v : LC G) (l : v = b ∨ v = bᶜ) (k : a ⊓ x ⊓ v ≠ ⊥) :
        ∃ w ∈ ⋃ a ∈ P, halves a, w ⊓ x ≠ ⊥ := by
      rw [inf_right_comm] at k
      exact ⟨a ⊓ v,Set.mem_iUnion₂.mpr ⟨a,m,by
        refine ⟨?_,fun e => k (by rw [show a ⊓ v = ⊥ from e,bot_inf_eq])⟩
        rcases l with rfl|rfl <;> simp⟩,k⟩
    exact (nonzero_part n b).elim (result b (.inl rfl)) (result bᶜ (.inr rfl))

lemma cells_finite (f : T.Finite) : (cells T).Finite := by
  obtain ⟨P,p,c,r⟩ := cell_cover f
  apply p.subset
  intro a m
  obtain ⟨b,h,e⟩ := r a m.1
  rwa [← cell_unique (c h) m e]

lemma cells_hit (f : T.Finite) (n : a ≠ ⊥) : ∃ b ∈ cells T, b ⊓ a ≠ ⊥ := by
  obtain ⟨P,_,c,r⟩ := cell_cover f
  obtain ⟨b,h,e⟩ := r a n
  exact ⟨b,c h,e⟩

lemma decides_move (k : ∀ a ∈ T, g⁻¹ • a ∈ T) (d : Decides T a) : Decides T (g • a) := by
  intro b m
  rw [← move_le g⁻¹,← move_le g⁻¹ (g • a) bᶜ,inv_smul_smul,move_c]
  exact d _ (k _ m)

lemma cells_move (k : ∀ g ∈ U, ∀ b ∈ T, g • b ∈ T)
    (u : g ∈ U) (m : a ∈ cells T) : g • a ∈ cells T := by
  refine ⟨fun e => m.1 ((MulAction.injective g) (e.trans (move_zero g).symm)),
    decides_move (k _ (inv_mem u)) m.2.1,?_⟩
  intro z d h
  rw [← move_le g⁻¹,inv_smul_smul]
  refine m.2.2 _ (decides_move (g := g⁻¹) (by rw [inv_inv];exact k _ u) d) ?_
  intro e
  apply h
  have v := congrArg (fun x : LC G => g • x) e
  simpa only [move_meet,smul_inv_smul,move_zero] using v

end LC
end
end PSV

