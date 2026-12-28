module

public import PSV.SmallerPair

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

def BoundValue (j k b : ℕ) :=
  ∀ (V : Type u) (G : Type v) [Group G] [MulAction G V]
    [FaithfulSMul G V] [IsPretransitive G V] (Γ : SimpleGraph V) (A : Subgroup G),
    A.Normal → A.FiniteIndex → A.index ≤ k → Data Γ A j →
    ∀ x : V, Nat.card (stabilizer G x) ≤ b

namespace SmallerTree
variable {d j : ℕ} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X : Subgroup G} {r b g : G} {y : Node d}
local notation "o" => root d
local notation "E₀" => generatedBy X r

attribute [local instance] onTree
local notation "L₀" => Image E₀ o
local notation "π₀" => send E₀ o
variable (F : TreeEdge X r y)

include F
lemma limitSize {H : Type w} [Group H] [MulAction H (Node d)] {A C : Subgroup H}
    {D : Type} [Group D] [Finite D] (q : G →* D) (f : Finite X) (p : StarPair A C y)
    (s : SameOn (sweep A y) A X) (t : SameOn (sweep A y) C (X ⊓ q.ker))
    (fin : (sweep A y).Finite) {k : ℕ} (h : BoundValue.{u,v} (sweep A y).ncard (Nat.card D) k)
    (g : Fin (k+1) → G) (m : ∀ i, g i ∈ X)
    (sep : ∀ i j, i ≠ j → ∃ z ∈ sweep E₀ o, g i • z ≠ g j • z) : False := by
  let N := q.ker.subgroupOf E₀
  let J := N.map π₀
  let _ : J.Normal := Subgroup.Normal.map (inferInstance : N.Normal) π₀ send_onto
  have eq : N.index = Nat.card ((E₀).map q) := relIndex_ker E₀ q
  let _ : N.FiniteIndex := finiteIndex_iff.mpr (eq.trans_ne Nat.card_pos.ne')
  let _ : J.FiniteIndex := FiniteIndex.map_of_surjective N send_onto
  have j : J.index ≤ Nat.card D :=
    (Nat.le_of_dvd (index_pos (H := N)) (N.index_map_dvd send_onto)).trans (eq.le.trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective))
  let P := Points.{u} E₀ o
  let z : P := origin _ _
  let _ : FaithfulSMul L₀ P := faithful
  let _ : IsPretransitive L₀ P := transitive
  have L := data_at.{u} F q.ker f p s t fin
  have n := h P L₀ (graph E₀ o) J inferInstance inferInstance j L z
  let _ := L.fin z
  let φ (i : Fin (k+1)) : stabilizer L₀ z :=
    ⟨π₀ ⟨g i,generators _ _ (m i)⟩,mem_stabilizer_iff.mpr
      (point_inj (mem_stabilizer_iff.mp (F.fix (m i))))⟩
  have inj : Function.Injective φ := by
    intro i j e
    by_contra v
    obtain ⟨w,u,b⟩ := sep i j v
    let a : P := ULift.up ⟨w,u⟩
    exact b (congrArg (fun s : stabilizer L₀ z => point (s.val • a)) e)
  have a := (Nat.card_le_card_of_injective φ inj).trans n
  rw [Nat.card_fin] at a
  omega
end SmallerTree

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {D : Type} [Group D] {X : Subgroup S.H} {r : S.H}
local instance act₁ (n : ℕ) : MulAction ((S.term n).G × D) (Node d) :=
  firstAction _ _ _
lemma approximated_orbit (v : X →* D) (k : X ≤ S.K x) (t : D) (h : z ∈ sweep (generatedBy X r) x) :
    ∀ᶠ i in along, z ∈ sweep (generatedBy (S.induced i v x k) (S.approx r i,t)) x := by
  obtain ⟨g,m,rfl⟩ := h
  let E (i) := generatedBy (S.induced i v x k) (S.approx r i,t)
  have w : ∃ f : S.Seq, (∀ a, S.Moves f a (g • a)) ∧ ∀ᶠ i in along, ∃ d, (f i,d) ∈ E i := by
    unfold generatedBy at m
    induction m using Subgroup.closure_induction with
    | mem g h =>
      rcases Set.mem_insert_iff.mp h with e|h
      · subst g
        exact ⟨S.approx r,S.approximates r,Eventually.of_forall fun _ => ⟨t,generator _ _⟩⟩
      exact ⟨S.approx g,S.approximates g,(S.on_finite g (S.disk_fin x 2)).mono
        fun i l => ⟨v ⟨g,h⟩,generators _ _ (S.induced_mem.mpr ⟨g,⟨h,rfl⟩,l⟩)⟩⟩
    | one => exact ⟨1,by simpa using S.mv_one,Eventually.of_forall fun _ => ⟨1,one_mem _⟩⟩
    | mul a b _ _ h j =>
      obtain ⟨f,l,u⟩ := h
      obtain ⟨g,m,w⟩ := j
      refine ⟨f*g,fun z => by rw [mul_smul];exact S.mv_mul (l _) (m _),?_⟩
      filter_upwards [u,w] with i ⟨t,c⟩ ⟨v,n⟩
      exact ⟨t*v,(E i).mul_mem c n⟩
    | inv a _ j =>
      obtain ⟨f,l,u⟩ := j
      refine ⟨f⁻¹,fun z => ?_,?_⟩
      · simpa only [smul_inv_smul] using S.mv_inv (l (a⁻¹ • z))
      filter_upwards [u] with i ⟨t,c⟩
      exact ⟨t⁻¹,(E i).inv_mem c⟩
  obtain ⟨f,u,a⟩ := w
  exact ((show ∀ᶠ i in along, f i • x = g • x from u x).and a).mono fun _ m =>
    ⟨_,m.2.choose_spec,m.1⟩
end Series

end
end PSV
