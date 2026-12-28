module

public import PSV.RestrictedAction

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace SmallerTree
variable {d j : ℕ} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X : Subgroup G} {r b g : G} {y : Node d}
local notation "o" => root d
local notation "E₀" => generatedBy X r

def restrictPerm (E : Subgroup G) (x : Node d) : E →* Equiv.Perm (sweep E x) where
  toFun g :=
    { toFun := fun z => ⟨g.val • z.val,sweep_go g.property z.property⟩
      invFun := fun z => ⟨g.val⁻¹ • z.val,sweep_back g.property z.property⟩
      left_inv := fun _ => Subtype.ext (inv_smul_smul _ _)
      right_inv := fun _ => Subtype.ext (smul_inv_smul _ _) }
  map_one' := Equiv.ext fun _ => Subtype.ext (one_smul G _)
  map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext (mul_smul _ _ _)

abbrev Points (E : Subgroup G) (x : Node d) := ULift.{u} (sweep E x)
abbrev Image (E : Subgroup G) (x : Node d) := ULift.{v} (restrictPerm E x).range
def send (E : Subgroup G) (x : Node d) : E →* Image E x :=
  MulEquiv.ulift.symm.toMonoidHom.comp (restrictPerm E x).rangeRestrict

variable {E : Subgroup G} {x : Node d}
lemma send_onto : Function.Surjective (send E x) :=
  MulEquiv.ulift.symm.surjective.comp (restrictPerm E x).rangeRestrict_surjective

@[instance_reducible] def onTree (E : Subgroup G) (x : Node d) :
    MulAction (Image E x) (Points.{u} E x) where
  smul g z := ULift.up (g.down.val z.down)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
attribute [local instance] onTree
def origin (E : Subgroup G) (x : Node d) : Points.{u} E x := ULift.up ⟨x,sweep_self _ _⟩
def point (z : Points.{u} E x) := z.down.val
lemma point_inj : Function.Injective (point.{u} (E := E) (x := x)) :=
  fun _ _ h => ULift.ext (Subtype.ext h)

lemma sent (g : E) (z : Points.{u} E x) :
    point (send E x g • z) = g.val • point z := rfl

lemma onto_point (z : Points.{u} E x) : ∃ g : E, g.val • x = point z := by
  obtain ⟨g,m,h⟩ := z.down.property
  exact ⟨⟨g,m⟩,h⟩

lemma faithful : FaithfulSMul (Image E x) (Points.{u} E x) := by
  constructor
  intro g h k
  apply ULift.ext
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact congrArg ULift.down (k (ULift.up z))

lemma transitive : IsPretransitive (Image E x) (Points.{u} E x) := by
  constructor
  intro z w
  obtain ⟨g,h⟩ := onto_point z
  obtain ⟨b,t⟩ := onto_point w
  exact ⟨send E x (b*g⁻¹),point_inj (by rw [sent,coe_mul,coe_inv,mul_smul,← h,inv_smul_smul,t])⟩

def graph (E : Subgroup G) (x : Node d) : SimpleGraph (Points.{u} E x) :=
  (tree d).comap point

lemma preserves (p : Preserves (tree d) G) : Preserves (graph.{u} E x) (Image E x) := by
  intro k z w
  obtain ⟨g,rfl⟩ := send_onto k
  exact p g.val (point z) (point w)

variable (F : TreeEdge X r y)
include F

lemma connected : (graph.{u} E₀ o).Connected := by
  let _ : Nonempty (Points.{u} E₀ o) := ⟨origin _ _⟩
  let base : Points.{u} E₀ o := origin _ _
  have aux (g) (p : Route X r d g) :
      ∃ z, point z = g • o ∧ (graph E₀ o).Reachable base z := by
    induction p with
    | @start g m => exact ⟨base,(mem_stabilizer_iff.mp (F.fix m)).symm,.refl _⟩
    | @step g b h m _ ih =>
      obtain ⟨w,hw,q⟩ := ih
      let z : Points.{u} E₀ o := ULift.up ⟨(g*r) • o,g*r,mul_mem h.inside (generator _ _),rfl⟩
      have j : (graph E₀ o).Adj w z := by
        change (tree d).Adj (point w) ((g*r) • o)
        rw [hw]
        exact F.adjacent g
      exact ⟨z,by rw [mul_smul,mem_stabilizer_iff.mp (F.fix m)];rfl,q.trans j.reachable⟩
  have v (z : Points.{u} E₀ o) : (graph E₀ o).Reachable base z := by
    obtain ⟨g,m⟩ := onto_point z
    obtain ⟨w,p,q⟩ := aux _ (F.route g.property)
    exact (point_inj (p.trans m)) ▸ q
  exact ⟨fun z w => (v z).symm.trans (v w)⟩

lemma transported (b : E₀) (z : Points.{u} E₀ o) (u : b.val • o = point z) (w : Points.{u} E₀ o) :
    (graph E₀ o).Adj z w ↔ b.val⁻¹ • point w ∈ sweep X y := by
  rw [← F.star]
  have k : b.val⁻¹ • point w ∈ sweep E₀ o := sweep_back b.property w.down.property
  rw [Set.mem_inter_iff,and_iff_left k]
  change (tree d).Adj (point z) (point w) ↔ (tree d).Adj o _
  rw [F.act b.val o,smul_inv_smul,u]

lemma localEquiv (b : E₀) (z : Points.{u} E₀ o) (u : b.val • o = point z) :
    ∃ e : (graph E₀ o).neighborSet z ≃ sweep X y,
      ∀ w, (e w).val = b.val⁻¹ • point w.val := by
  let f (w : (graph E₀ o).neighborSet z) : sweep X y :=
    ⟨_,(transported F b z u w.val).mp w.property⟩
  have i : Function.Injective f := fun _ _ h => Subtype.ext (point_inj
    ((MulAction.injective b.val⁻¹) (congrArg Subtype.val h)))
  have s : Function.Surjective f := by
    intro w
    have j := F.star.ge w.property
    let a : Points.{u} E₀ o := ULift.up ⟨b.val • w.val,sweep_go b.property j.2⟩
    have e : b.val⁻¹ • point a = w.val := inv_smul_smul _ _
    exact ⟨⟨a,(transported F b z u a).mpr (by rw [e];exact w.property)⟩,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective f ⟨i,s⟩,fun _ => rfl⟩
end SmallerTree

end
end PSV
