module

public import GS.Partition

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [Clean G]

omit [T2Space G] in
lemma uniform_small (o : CO U) {T : Set G} (k : IsCompact T) :
    ∃ V : Subgroup G, CO V ∧
      ∀ a ∈ T, ∀ b ∈ V, a*b*a⁻¹ ∈ U ∧ a⁻¹*b*a ∈ U := by
  obtain ⟨F,_,hit⟩ := compact_cover (k.union k.inv) (near_open o.2)
  have f : ∀ᶠ b in 𝓝 (1 : G), ∀ r ∈ F, r⁻¹*b*r ∈ U :=
    (eventually_all_finite F.finite_toSet).mpr fun r _ =>
      (pull_tend r).eventually (near_open o.2)
  obtain ⟨V,v,s⟩ := Clean.base _ f
  have p (a : G) (m : a ∈ T ∪ T⁻¹) (b : G) (h : b ∈ V) : a⁻¹*b*a ∈ U := by
    obtain ⟨r,u,j⟩ := hit _ m
    have e := U.mul_mem (U.mul_mem (U.inv_mem j) (s b h r u)) j
    simpa [mul_assoc] using e
  exact ⟨V,v,fun a m b h => ⟨by simpa using p a⁻¹ (Or.inr (by simpa)) b h,p a (Or.inl m) b h⟩⟩

namespace LC
variable {P : Set (LC G)}
lemma cycle (f : P.Finite) (n : P.Nonempty)
    (step : ∀ x ∈ P, ∃ y ∈ P, ∃ g : G, g • y < x) :
    ∃ a : LC G, ∃ g : G, g • a < a := by
  have h (x : P) : ∃ y : P, ∃ g : G, g • y.val < x.val := by
    obtain ⟨y,m,g,v⟩ := step x x.property
    exact ⟨⟨y,m⟩,g,v⟩
  choose r s e using h
  let a : P := ⟨n.choose,n.choose_spec⟩
  let u (i : ℕ) := r^[i] a
  have t (i : ℕ) : s (u i) • (u (i+1)).val < (u i).val := by
    unfold u
    rw [Function.iterate_succ_apply']
    exact e _
  have j (i k : ℕ) (p : i < k) : ∃ g : G, g • (u k).val < (u i).val := by
    induction k, p using Nat.le_induction with
    | base => exact ⟨_,t i⟩
    | succ k _ ih =>
      obtain ⟨g,l⟩ := ih
      exact ⟨g*s (u k),by rw [mul_smul];exact ((move_lt g _ _).mpr (t k)).trans l⟩
  let _ := f.fintype
  obtain ⟨i,k,q,b⟩ := Finite.exists_ne_map_eq_of_infinite u
  rcases q.lt_or_gt with l|l
  · have h := j i k l
    rw [b] at h
    exact ⟨_,h⟩
  have h := j k i l
  rw [b] at h
  exact ⟨_,h⟩

theorem compression (o : CO U) (faith : FaithOn U) (nt : (⊤ : LC G) ≠ ⊥)
    (core : U.normalCore = ⊥) {T : Set G} (k : IsCompact T) (gen : Subgroup.closure T = ⊤) :
    ∃ a : LC G, ∃ g : G, g • a < a := by
  obtain ⟨V,v,small⟩ := uniform_small o k
  obtain ⟨P,p⟩ := partition o faith v.2
  obtain ⟨b,hb,_⟩ := p.cover _ nt
  apply cycle p.fin ⟨b,hb⟩
  intro x hx
  obtain ⟨a,ma,na,_⟩ := kill_thin (rigid_large o (p.nonzero _ hx))
    (Eventually.of_forall (fun _ => True.intro))
  by_contra! no
  have stay (g : G) (u : g*a*g⁻¹ ∈ U) : g*a*g⁻¹ ∈ V := by
    by_contra e
    obtain ⟨y,m,l⟩ := p.found u ((rigid_support ma).translate g) e
    have h := (move_lt g⁻¹ _ _).mpr l
    rw [inv_smul_smul] at h
    exact no y m g⁻¹ h
  have n : a ∈ U.normalCore := by
    intro g
    have l : g ∈ Subgroup.closure T := by rw [gen];trivial
    induction l using Subgroup.closure_induction_left with
    | one => simpa using ma.1
    | mul_left b h g _ ih =>
      simpa only [mul_inv_rev,mul_assoc] using (small b h _ (stay g ih)).1
    | inv_mul_cancel b h g _ ih =>
      simpa only [mul_inv_rev,mul_assoc,inv_inv] using (small b h _ (stay g ih)).2
  exact na (Subgroup.mem_bot.mp (core ▸ n))

end LC
end
end GS
