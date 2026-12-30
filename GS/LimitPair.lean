module

public import GS.Generation

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series
open Topology TopologicalSpace

lemma H_act : Preserves (tree d) S.H := by
  rintro ⟨_,b,m,rfl⟩
  exact (S.automorphism m).1

lemma H_keep (g : S.H) (x : Node d) : colour (g • x) = colour x := by
  obtain ⟨_,a,m,rfl⟩ := g
  exact S.keeps m x

lemma H_trans (x y : Node d) (t : colour y = colour x) : ∃ g : S.H, g • x = y := by
  obtain ⟨a,m,e⟩ := S.trans x y t
  exact ⟨⟨a.1,a,m,rfl⟩,e⟩

lemma H_faith : FaithfulSMul S.H (Node d) :=
  ⟨fun h => Subtype.ext (Equiv.Perm.ext h)⟩

section
variable {x : Node d} {j : ℕ} (l : (tree d).neighborSet x ≃ Fin j)
lemma star_char {X : Type w} [Group X] [MulAction X (Node d)] (p : Preserves (tree d) X)
    (g : stabilizer X x) (σ : Equiv.Perm (Fin j)) :
    starHom p x l g = σ ↔ ∀ u : (tree d).neighborSet x,
      g.val • u.val = (l.symm (σ (l u))).val := by
  constructor
  · intro a u
    have e := starHom_apply p x l g u
    rw [a] at e
    exact congrArg Subtype.val (l.symm_apply_eq.mpr e).symm
  intro h
  apply Equiv.Perm.ext
  intro i
  obtain ⟨v,rfl⟩ := l.surjective i
  rw [starHom_apply]
  exact l.eq_symm_apply.mp (Subtype.ext (h v))

def localList (B : S.Parts) (σ : Equiv.Perm (Fin j)) (i : ℕ) :=
  ∃ g : stabilizer (S.term i).G x, g.val ∈ B i ∧
    starHom (S.term i).D.act x l g = σ

def localLimit (B : S.Parts) (σ : Equiv.Perm (Fin j)) :=
  ∃ g : stabilizer S.H x, g.val.val ∈ S.view B ∧ starHom S.H_act x l g = σ

theorem pair_test (B : S.Parts) (σ : Equiv.Perm (Fin j)) :
    S.localLimit l B σ ↔ ∀ᶠ i in along, S.localList l B σ i := by
  let _ := Fintype.ofEquiv (Fin j) l.symm
  constructor
  · rintro ⟨g,⟨a,⟨k,r,b⟩,e⟩,v⟩
    change a.1 = g.val.val at e
    have o : S.Moves k x x := by
      have m := r.1 x
      rwa [e,show g.val.val x = x from mem_stabilizer_iff.mp g.property] at m
    filter_upwards [b,o,eventually_all.mpr
      (fun y : (tree d).neighborSet x => show ∀ᶠ i in along, k i • y.val = a.1 y.val
        from r.1 _)] with i hi u h
    let r₁ : stabilizer (S.term i).G x := ⟨k i,mem_stabilizer_iff.mpr u⟩
    refine ⟨r₁,hi,(star_char l _ r₁ σ).mpr (fun y => ?_)⟩
    exact (h y).trans ((congrArg (fun q : Equiv.Perm (Node d) => q y.val) e).trans ((star_char l _ _ _).mp v y))
  intro t
  obtain ⟨k,m⟩ := uchoose (P := fun i g => g.val ∈ B i ∧
    starHom (S.term i).D.act x l g = σ)
    (Y := fun i => ↥(stabilizer (S.term i).G x)) t
  let f : S.Seq := fun i => (k i).val
  have fix : S.Moves f x x := Eventually.of_forall fun i =>
    mem_stabilizer_iff.mp (k i).property
  obtain ⟨a,r⟩ := S.realize fix
  let g : stabilizer S.H x :=
    ⟨⟨a.1,a,S.all_mem r,rfl⟩,mem_stabilizer_iff.mpr (S.mv_only (r.1 _) fix)⟩
  refine ⟨g,⟨a,⟨f,r,m.mono (fun _ t => t.1)⟩,rfl⟩,(star_char l _ g σ).mpr ?_⟩
  intro y
  obtain ⟨i,u,v⟩ := (m.and (r.1 y.val)).exists
  exact v.symm.trans ((star_char l _ _ _).mp u.2 y)

/-- Finite tests decide the whole local image, since there are only
finitely many star permutations. -/
theorem paired_images (B : S.Parts) :
    ∀ᶠ i in along, ∀ σ, S.localLimit l B σ ↔ S.localList l B σ i := by
  rw [eventually_all]
  intro σ
  by_cases h : S.localLimit l B σ
  · exact ((S.pair_test l B σ).mp h).mono fun _ m => iff_of_true h m
  exact (une.mpr (mt (S.pair_test l B σ).mpr h)).mono fun _ m => iff_of_false h m

end

theorem local_pair (x : Node d) :
    At S.H_act (S.H₀.subgroupOf S.H) x (d (colour x)) := by
  let _ := Set.finite_coe_iff.mpr (S.star_finite x)
  let _ := Fintype.ofFinite ((tree d).neighborSet x)
  let Y := ((tree d).neighborSet x ≃ Fin (d (colour x)))
  have chooseLab (i : ℕ) : ∃ l : Y, Weak (starHom (S.term i).D.act x l).range
      (((S.term i).A.subgroupOf (stabilizer (S.term i).G x)).map
        (starHom (S.term i).D.act x l)) := (S.term i).full.pair x
  choose L ok using chooseLab
  have lab : ∀ᶠ i in along, ∃ l ∈ (Set.univ : Set Y), L i = l :=
    Eventually.of_forall fun i => ⟨L i,Set.mem_univ _,rfl⟩
  obtain ⟨l,_,u⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_univ : (Set.univ : Set Y).Finite)).mp lab
  obtain ⟨i,q,a,b⟩ := (u.and ((S.paired_images l S.all).and (S.paired_images l S.small))).exists
  have w := ok i
  rw [q] at w
  refine ⟨l,?_⟩
  have e : (starHom S.H_act x l).range = (starHom (S.term i).D.act x l).range := by
    ext σ
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨k,_,v⟩ := (a _).mp ⟨g,g.val.property,rfl⟩
      exact ⟨k,v⟩
    rintro ⟨g,rfl⟩
    obtain ⟨k,_,v⟩ := (a _).mpr ⟨g,trivial,rfl⟩
    exact ⟨k,v⟩
  have e' : ((S.H₀.subgroupOf S.H).subgroupOf (stabilizer S.H x)).map (starHom S.H_act x l) =
      ((S.term i).A.subgroupOf (stabilizer (S.term i).G x)).map (starHom (S.term i).D.act x l) :=
    Subgroup.ext b
  rwa [e,e']

lemma lift_stabilizer (x : Node d) (a : S.H₀) (h : a.val x = x) :
    ∃ b ∈ S.AA, b.1 = a.val ∧ b.1 x = x := by
  obtain ⟨b,v,e⟩ := S.lifts_H₀ a
  exact ⟨b,v,e,by rwa [e]⟩

end Series
end
end GS
