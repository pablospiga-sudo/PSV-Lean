import GS

/- This file gives a second interface to the two-type theorem.
The hypotheses below use only the action on vertices, the graph, and
ordinary permutations and subgroups. The local groups are specified
element by element. No quotient group or star homomorphism occurs in
the statement. -/
namespace StatementCheck
open SimpleGraph MulAction Subgroup
open scoped Pointwise
universe u v
variable {d : ℕ} {V : Type u} {G : Type v} [Group G] [MulAction G V]
  {Γ : SimpleGraph V} {x : V}

def induced (A : Subgroup G) (i : Γ.neighborSet x ≃ Fin d) (s : Equiv.Perm (Fin d)) : Prop :=
  ∃ g ∈ A, g • x = x ∧ ∀ z : Γ.neighborSet x, g • z.val = (i.symm (s (i z))).val

def condition (A : Subgroup G) (i : Γ.neighborSet x ≃ Fin d) : Prop :=
  (∀ j k, ∃ s, induced (⊤ : Subgroup G) i s ∧ s j = k) ∧
  ∀ N : Subgroup (Equiv.Perm (Fin d)), (∀ s ∈ N, induced A i s) →
    (∀ g, induced (⊤ : Subgroup G) i g → ∀ s ∈ N, g*s*g⁻¹ ∈ N) →
    (∀ j k, ∃ s ∈ N, s j = k) ∨ (∀ s ∈ N, ∀ j, s j = j → s = 1)

lemma matches_image (p : PSV.Preserves Γ G) (A : Subgroup G)
    (i : Γ.neighborSet x ≃ Fin d) (s : Equiv.Perm (Fin d)) :
    induced A i s ↔ s ∈ (A.subgroupOf (stabilizer G x)).map (PSV.starHom p x i) := by
  constructor
  · rintro ⟨g,m,f,h⟩
    let a : stabilizer G x := ⟨g,mem_stabilizer_iff.mpr f⟩
    refine ⟨a,m,Equiv.Perm.ext (fun j => ?_)⟩
    obtain ⟨z,rfl⟩ := i.surjective j
    rw [PSV.starHom_apply,← Equiv.eq_symm_apply]
    exact Subtype.ext (h z)
  rintro ⟨g,m,rfl⟩
  refine ⟨g.val,m,mem_stabilizer_iff.mp g.property,fun z => ?_⟩
  rw [PSV.starHom_apply,Equiv.symm_apply_apply]

lemma translate (p : PSV.Preserves Γ G) (A : Subgroup G) (n : A.Normal)
    (i : Γ.neighborSet x ≃ Fin d) (r : condition A i) :
    GS.Weak (PSV.starHom p x i).range ((A.subgroupOf (stabilizer G x)).map (PSV.starHom p x i)) := by
  have full (s : Equiv.Perm (Fin d)) :
      induced (⊤ : Subgroup G) i s ↔ s ∈ (PSV.starHom p x i).range := by
    rw [matches_image p,top_subgroupOf,Subgroup.map_top]
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨g,_,rfl⟩
    exact ⟨g,rfl⟩
  · rintro _ ⟨g,rfl⟩ _ ⟨k,m,rfl⟩
    exact ⟨g*k*g⁻¹,n.conj_mem k.val m g.val,by rw [map_mul,map_mul,map_inv]⟩
  · intro j k
    obtain ⟨s,m,t⟩ := r.1 j k
    exact ⟨s,(full s).mp m,t⟩
  intro N v u
  exact r.2 N (fun s m => (matches_image p A i s).mpr (v m)) (fun g m => u g ((full g).mp m))

theorem explicit_relative (a b h : ℕ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    ∃ c : ℕ, 0 < c ∧
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
      (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
      (∀ (g : G) (x y : V), Γ.Adj x y ↔ Γ.Adj (g • x) (g • y)) →
      ∀ A : Subgroup G, A.Normal → A.FiniteIndex → A.index ≤ h →
      ∀ x y, Γ.Adj x y →
      ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
      condition A i → condition A j →
      Nat.card {g : G // g • x = x ∧ g • y = y} ≤ c := by
  obtain ⟨c,m,k⟩ := GS.two_type.{u,v} a b h ha hb hh
  refine ⟨c,m,?_⟩
  intro V G _ _ _ Γ s f p A n h l x y e i j r t
  exact k V G Γ s f p A n h l x y e i j (translate p A n i r) (translate p A n j t)

#print axioms explicit_relative

/- With A = G the condition is precisely semiprimitivity. The same
permutations are used for testing transitivity and normality. -/
theorem explicit_semiprimitive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℕ, 0 < c ∧
    ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
      (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
      (∀ (g : G) (x y : V), Γ.Adj x y ↔ Γ.Adj (g • x) (g • y)) →
      ∀ x y, Γ.Adj x y →
      ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
      condition (⊤ : Subgroup G) i → condition (⊤ : Subgroup G) j →
      Nat.card {g : G // g • x = x ∧ g • y = y} ≤ c ∧
      Nat.card {g : G // g • x = x} ≤ a*c ∧ Nat.card {g : G // g • y = y} ≤ b*c ∧
      Nat.card {g : G // g • ({x,y} : Set V) = {x,y}} ≤ 2*c := by
  obtain ⟨c,m,k⟩ := GS.semiprimitive.{u,v} a b ha hb
  refine ⟨c,m,?_⟩
  intro V G _ _ _ Γ s f p x y e i j r t
  have l := translate p ⊤ inferInstance i r
  have u := translate p ⊤ inferInstance j t
  rw [top_subgroupOf,Subgroup.map_top,GS.weak_self] at l u
  exact k V G Γ s f p x y e i j l u

#print axioms explicit_semiprimitive
end StatementCheck
