module

public import PSV.Generation

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series
open Topology TopologicalSpace

lemma H_act : Preserves (tree d) S.H := by
  rintro ⟨_,b,m,rfl⟩
  exact (S.automorphism m).1

lemma H_trans : IsPretransitive S.H (Node d) := by
  constructor
  intro x y
  obtain ⟨a,m,e⟩ := S.trans x y
  exact ⟨⟨a.1,a,m,rfl⟩,e⟩

lemma H_faith : FaithfulSMul S.H (Node d) :=
  ⟨fun h => Subtype.ext (Equiv.Perm.ext h)⟩

lemma star_char {X : Type w} [Group X] [MulAction X (Node d)] (p : Preserves (tree d) X)
    (g : stabilizer X (root d)) (σ : Equiv.Perm (Fin d)) :
    starHom p (root d) S.label g = σ ↔ ∀ u : (tree d).neighborSet (root d),
      g.val • u.val = (S.label.symm (σ (S.label u))).val := by
  constructor
  · intro a u
    have e := starHom_apply p (root d) S.label g u
    rw [a] at e
    exact congrArg Subtype.val (S.label.symm_apply_eq.mpr e).symm
  intro h
  apply Equiv.Perm.ext
  intro i
  obtain ⟨v,rfl⟩ := S.label.surjective i
  rw [starHom_apply]
  exact S.label.eq_symm_apply.mp (Subtype.ext (h v))

def localList (B : S.Parts) (σ : Equiv.Perm (Fin d)) (i : ℕ) :=
  ∃ g : stabilizer (S.term i).G (root d), g.val ∈ B i ∧
    starHom (S.term i).D.act (root d) S.label g = σ

def localLimit (B : S.Parts) (σ : Equiv.Perm (Fin d)) :=
  ∃ g : stabilizer S.H (root d), g.val.val ∈ S.view B ∧ starHom S.H_act (root d) S.label g = σ

theorem pair_test (B : S.Parts) (σ : Equiv.Perm (Fin d)) :
    S.localLimit B σ ↔ ∀ᶠ i in along, S.localList B σ i := by
  let _ := Fintype.ofEquiv (Fin d) S.label.symm
  constructor
  · rintro ⟨g,⟨a,⟨k,r,b⟩,e⟩,v⟩
    change a.1 = g.val.val at e
    have o : S.Moves k (root d) (root d) := by
      have m := r.1 (root d)
      rwa [e,show g.val.val (root d) = root d from mem_stabilizer_iff.mp g.property] at m
    filter_upwards [b,o,eventually_all.mpr
      (fun y : (tree d).neighborSet (root d) => show ∀ᶠ i in along, k i • y.val = a.1 y.val
        from r.1 _)] with i hi u h
    let l : stabilizer (S.term i).G (root d) := ⟨k i,mem_stabilizer_iff.mpr u⟩
    refine ⟨l,hi,(S.star_char _ l σ).mpr (fun y => ?_)⟩
    exact (h y).trans ((congrArg (fun q : Equiv.Perm (Node d) => q y.val) e).trans ((S.star_char _ _ _).mp v y))
  intro t
  obtain ⟨k,m⟩ := uchoose (P := fun i g => g.val ∈ B i ∧
    starHom (S.term i).D.act (root d) S.label g = σ)
    (Y := fun i => ↥(stabilizer (S.term i).G (root d))) t
  let f : S.Seq := fun i => (k i).val
  have fix : S.Moves f (root d) (root d) := Eventually.of_forall fun i =>
    mem_stabilizer_iff.mp (k i).property
  obtain ⟨a,r⟩ := S.realize fix
  let g : stabilizer S.H (root d) :=
    ⟨⟨a.1,a,S.all_mem r,rfl⟩,mem_stabilizer_iff.mpr (S.mv_only (r.1 _) fix)⟩
  refine ⟨g,⟨a,⟨f,r,m.mono (fun _ t => t.1)⟩,rfl⟩,(S.star_char _ g σ).mpr ?_⟩
  intro y
  obtain ⟨i,u,v⟩ := (m.and (r.1 y.val)).exists
  exact v.symm.trans ((S.star_char _ _ _).mp u.2 y)

theorem local_pair :
    (starHom S.H_act (root d) S.label).range = c.1 ∧
    ((S.H₀.subgroupOf S.H).subgroupOf (stabilizer S.H (root d))).map
      (starHom S.H_act (root d) S.label) = c.2.1 := by
  constructor
  · ext σ
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨i,y,_,b⟩ := ((S.pair_test S.all _).mp ⟨g,g.val.property,rfl⟩).exists
      rw [← (S.mark i).1]
      exact ⟨y,b⟩
    intro m
    obtain ⟨g,_,t⟩ := (S.pair_test S.all σ).mpr (Eventually.of_forall fun i => by
      have e := m
      rw [← (S.mark i).1] at e
      obtain ⟨g,t⟩ := e
      exact ⟨g,trivial,t⟩)
    exact ⟨g,t⟩
  ext σ
  change S.localLimit S.small σ ↔ _
  rw [S.pair_test]
  have e (i : ℕ) : S.localList S.small σ i ↔ σ ∈ c.2.1 := by
    rw [← (S.mark i).2]
    rfl
  simp only [e,eventually_const]

lemma lift_stabilizer (x : Node d) (a : S.H₀) (h : a.val x = x) :
    ∃ b ∈ S.AA, b.1 = a.val ∧ b.1 x = x := by
  obtain ⟨b,v,e⟩ := S.lifts_H₀ a
  exact ⟨b,v,e,by rwa [e]⟩

end Series
end
end PSV
