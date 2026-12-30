module
public import GS.SmallerPair

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

lemma finite_translate {V : Type u} {G : Type v} [Group G] [MulAction G V] {x : V}
    (h : Finite (stabilizer G x)) (g : G) : Finite (stabilizer G (g • x)) := by
  rw [← cj_stab]
  exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp h).image _)

def GraphValue (a b k r : ℕ) :=
  ∀ (V : Type) (G : Type v) [Group G] [MulAction G V] [FaithfulSMul G V]
    (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
    ∀ (p : Preserves Γ G) (A : Subgroup G), A.Normal → A.FiniteIndex → A.index ≤ k →
    ∀ x y, Γ.Adj x y → At p A x a → At p A y b → Nat.card (edge G x y) ≤ r

namespace Domain
attribute [local instance] onTree
variable {d : Degrees} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X Y : Subgroup G} {x y z : Node d} {g b : G}

variable (F : Joined X Y x y)
include F

lemma limitSize {H : Type w} [Group H] [MulAction H (Node d)] {A C B T : Subgroup H}
    {D : Type} [Group D] [Finite D] (q : G →* D) (f : Finite X) (f' : Finite Y)
    (p : StarPair A C y ∨ C = ⊥) (p' : StarPair B T x ∨ T = ⊥)
    (s : SameOn (sweep A y) A X) (t : SameOn (sweep A y) C (X ⊓ q.ker))
    (s' : SameOn (sweep B x) B Y) (t' : SameOn (sweep B x) T (Y ⊓ q.ker))
    (fin : (sweep A y).Finite) (fin' : (sweep B x).Finite)
    {k : ℕ} (h : GraphValue.{v} (sweep A y).ncard (sweep B x).ncard (Nat.card D) k)
    (g : Fin ((sweep A y).ncard*k+1) → G) (m : ∀ i, g i ∈ X)
    (sep : ∀ i j, i ≠ j → ∃ z ∈ patch X Y x y, g i • z ≠ g j • z) : False := by
  let U := ofEdge X Y x y
  let N := q.ker.subgroupOf U.E
  let J := N.map U.send
  let _ : J.Normal := Subgroup.Normal.map (inferInstance : N.Normal) U.send U.onto
  have eq : N.index = Nat.card (U.E.map q) := relIndex_ker U.E q
  let _ : N.FiniteIndex := finiteIndex_iff.mpr (eq.trans_ne Nat.card_pos.ne')
  let _ : J.FiniteIndex := FiniteIndex.map_of_surjective N U.onto
  have j : J.index ≤ Nat.card D :=
    (Nat.le_of_dvd (index_pos (H := N)) (N.index_map_dvd U.onto)).trans (eq.le.trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective))
  let u : U.M := ⟨x,Or.inl (sweep_self _ _)⟩
  let v : U.M := ⟨y,Or.inr (sweep_self _ _)⟩
  let _ : FaithfulSMul U.Image U.M := U.faithful
  have flipE : U.E = Y ⊔ X := sup_comm _ _
  have flipM : U.M = patch Y X y x := by
    change patch X Y x y = _
    rw [patch,patch,sup_comm X Y,Set.union_comm]
  have atX : At (U.preserves F.act) J u (sweep A y).ncard :=
    data_at F rfl u rfl rfl q.ker p s t fin
  have atY : At (U.preserves F.act) J v (sweep B x).ncard :=
    data_at F.symm flipE v rfl flipM q.ker p' s' t' fin'
  have all (z : U.M) : Finite (stabilizer U.Image z) := by
    rcases (show z.val ∈ patch X Y x y from z.property) with ⟨b,hb,l⟩ | ⟨b,hb,l⟩
    · have a : U.send ⟨b,hb⟩ • u = z := Subtype.ext l
      rw [← a]; exact finite_translate (finite_end F rfl u rfl f) _
    have a : U.send ⟨b,hb⟩ • v = z := Subtype.ext l
    rw [← a]; exact finite_translate (finite_end F.symm flipE v rfl f') _
  have e : U.graph.Adj u v := F.edge
  have n := h U.M U.Image U.graph (U.connected F rfl) all (U.preserves F.act)
    J inferInstance inferInstance j u v e atX atY
  let _ := all u
  let φ (i : Fin ((sweep A y).ncard*k+1)) : stabilizer U.Image u :=
    ⟨U.send ⟨g i,mem_sup_left (m i)⟩,mem_stabilizer_iff.mpr
      (Subtype.ext (show g i • x = x from mem_stabilizer_iff.mp (F.fix (m i))))⟩
  have inj : Function.Injective φ := by
    intro i j e
    by_contra v
    obtain ⟨w,r,b⟩ := sep i j v
    let a : U.M := ⟨w,r⟩
    exact b (congrArg (fun s : stabilizer U.Image u => (s.val • a).val) e)
  have a := Nat.card_le_card_of_injective φ inj
  rw [Nat.card_fin,atX.order e] at a
  exact Nat.not_succ_le_self _ (a.trans (Nat.mul_le_mul_left _ n))
end Domain
end
end GS
