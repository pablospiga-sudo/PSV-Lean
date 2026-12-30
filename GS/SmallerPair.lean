module
public import GS.Subtree
public import GS.Orbit

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

section
variable {V : Type u} {H : Type w} [Group H] [MulAction H V]
variable {A C : Subgroup H} {y : V} {j : ℕ} {η : Fin j → V}
lemma restricted_pair (h : StarPair A C y ∨ C = ⊥) (i : Function.Injective η)
    (r : Set.range η = sweep A y) {P Q : Subgroup (Equiv.Perm (Fin j))}
    (p : Represents η A P) (q : Represents η C Q) : Weak P Q := by
  rcases h with k|rfl
  · exact weak_of_relative (k.image i r p q)
  have e : Q = ⊥ := by
    refine eq_bot_iff.mpr fun s m => mem_bot.mpr (Equiv.ext fun a => i ?_)
    obtain ⟨g,b,u⟩ := q.2 _ m
    rw [← u,mem_bot.mp b,one_smul];rfl
  rw [e,weak_bot]
  intro a b
  have move (s) : η s ∈ sweep A y := r ▸ Set.mem_range_self _
  obtain ⟨g,m,d⟩ := sweep_between (move a) (move b)
  obtain ⟨u,n,l⟩ := p.1 g m
  exact ⟨u,n,i ((l a).symm.trans d)⟩
end

namespace Domain
attribute [local instance] onTree
variable {d : Degrees} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X Y : Subgroup G} {x y z : Node d} {g b : G}

variable {U : Domain d G} (F : Joined X Y x y) (le : U.E = X ⊔ Y)
  (z : U.M) (hz : z.val = x)

include F le hz
lemma lifted (b : U.E) (m : U.send b ∈ stabilizer U.Image z) : b.val ∈ X := by
  have k := congrArg Subtype.val (mem_stabilizer_iff.mp m)
  rw [U.sent,hz] at k
  exact F.vertex (le ▸ b.property) k

lemma finite_end (f : Finite X) : Finite (stabilizer U.Image z) := by
  let φ (g : X) : stabilizer U.Image z :=
    ⟨U.send ⟨g.val,le.ge (mem_sup_left g.property)⟩,mem_stabilizer_iff.mpr (Subtype.ext (by
      rw [U.sent,hz];exact mem_stabilizer_iff.mp (F.fix g.property)))⟩
  apply Finite.of_surjective φ
  rintro ⟨b,h⟩
  obtain ⟨a,rfl⟩ := U.onto b
  exact ⟨⟨a.val,lifted F le z hz a h⟩,rfl⟩

lemma action_at (N : Subgroup G) {j : ℕ}
    (e : U.graph.neighborSet z ≃ Fin j) (η : Fin j → Node d)
    (w : ∀ i, η i = (e.symm i).val.val) :
    Represents η (X ⊓ N) ((((N.subgroupOf U.E).map U.send).subgroupOf (stabilizer U.Image z)).map
      (starHom (U.preserves F.act) z e)) := by
  let f := starHom (U.preserves F.act) z e
  have eq (b : U.E) (h : U.send b ∈ stabilizer U.Image z) :
      Records η b.val (f ⟨_,h⟩) := by
    intro i
    let k : stabilizer U.Image z := ⟨_,h⟩
    have m := starHom_apply (U.preserves F.act) z e k (e.symm i)
    rw [e.apply_symm_apply] at m
    change b.val • η i = η (starHom _ _ _ k i)
    rw [w,w,m,e.symm_apply_apply]
    rfl
  constructor
  · intro g m
    let b : U.E := ⟨g,le.ge (mem_sup_left m.1)⟩
    have h : U.send b ∈ stabilizer U.Image z :=
      mem_stabilizer_iff.mpr (Subtype.ext (by rw [U.sent,hz];exact mem_stabilizer_iff.mp (F.fix m.1)))
    exact ⟨_,⟨⟨_,h⟩,⟨b,m.2,rfl⟩,rfl⟩,eq b h⟩
  rintro _ ⟨⟨k,h⟩,m,rfl⟩
  change k ∈ (N.subgroupOf U.E).map U.send at m
  obtain ⟨b,hb,rfl⟩ := m
  exact ⟨b.val,⟨lifted F le z hz b h,hb⟩,eq b h⟩

lemma data_at {H : Type w} [Group H] [MulAction H (Node d)] {A C : Subgroup H}
    (s : U.M = patch X Y x y)
    (N : Subgroup G) (p : StarPair A C y ∨ C = ⊥)
    (a : SameOn (sweep A y) A X) (b : SameOn (sweep A y) C (X ⊓ N))
    (fin : (sweep A y).Finite) :
    At (U.preserves F.act) ((N.subgroupOf U.E).map U.send) z (sweep A y).ncard := by
  let _ := fin.to_subtype
  have star : (tree d).neighborSet z.val ∩ U.M = sweep A y := by rw [hz,s,F.star,a.sweeps]
  let r (w : U.graph.neighborSet z) : sweep A y := ⟨w.val.val,star.le ⟨w.property,w.val.property⟩⟩
  have inj : Function.Injective r := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun w : sweep A y => w.val) h))
  have sur : Function.Surjective r := fun w =>
    ⟨⟨⟨w.val,(star.ge w.property).2⟩,(star.ge w.property).1⟩,rfl⟩
  let l := Finite.equivFin (sweep A y)
  let e := (Equiv.ofBijective r ⟨inj,sur⟩).trans l
  let η (i) := (l.symm i).val
  have t : Set.range η = sweep A y := by
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨i,rfl⟩
      exact (l.symm i).property
    intro b h
    exact ⟨l ⟨b,h⟩,congrArg Subtype.val (l.symm_apply_apply _)⟩
  have k (i) : η i = (e.symm i).val.val := by
    exact congrArg Subtype.val ((Equiv.ofBijective r ⟨inj,sur⟩).apply_symm_apply (l.symm i)).symm
  refine ⟨e,restricted_pair p (Subtype.val_injective.comp l.symm.injective) t
    (a.transfer t ?_) (b.transfer t (action_at F le z hz N e η k))⟩
  have m := action_at F le z hz ⊤ e η k
  rw [inf_top_eq,top_subgroupOf,map_top_of_surjective _ U.onto,top_subgroupOf,Subgroup.map_top] at m
  exact m
end Domain
end
end GS
