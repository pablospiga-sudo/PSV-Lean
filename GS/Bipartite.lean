module
public import GS.Completion
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Converse
namespace Amalgam
variable {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))}
variable {X Y G : Type} [Group X] [Group Y] [Group G]
variable (P : Labelling X L) (Q : Labelling Y M) (σ : P.edge ≃* Q.edge)

variable {P Q σ}
namespace Completion
variable (D : Completion P Q σ G)
abbrev Nodes := (G ⧸ D.left.range) ⊕ (G ⧸ D.right.range)
def x : D.Nodes := Sum.inl ↑(1:G)
def y : D.Nodes := Sum.inr ↑(1:G)
lemma separate (g : G) : g • D.x ≠ D.y := by
  change Sum.inl (g • (↑(1:G) : G ⧸ D.left.range)) ≠ (Sum.inr _ : D.Nodes)
  exact Sum.inl_ne_inr
lemma fixX (g : G) : g • D.x = D.x ↔ g ∈ D.left.range := by
  change Sum.inl (g • (↑(1:G) : G ⧸ D.left.range)) = (Sum.inl _ : D.Nodes) ↔ _
  rw [Sum.inl.injEq,← mem_stabilizer_iff,stabilizer_quotient]
lemma fixY (g : G) : g • D.y = D.y ↔ g ∈ D.right.range := by
  change Sum.inr (g • (↑(1:G) : G ⧸ D.right.range)) = (Sum.inr _ : D.Nodes) ↔ _
  rw [Sum.inr.injEq,← mem_stabilizer_iff,stabilizer_quotient]
lemma tipX (u : X) : D.left u • D.y = D.y ↔ u ∈ P.edge := by
  rw [D.fixY]
  exact ⟨D.exactLeft _,fun m => ⟨_,(D.matching ⟨u,m⟩).symm⟩⟩
lemma tipY (v : Y) : D.right v • D.x = D.x ↔ v ∈ Q.edge := by
  rw [D.fixX]
  constructor
  · rintro ⟨u,h⟩
    let z : P.edge := ⟨u,D.exactLeft u ⟨v,h.symm⟩⟩
    exact (D.rinj ((D.matching z).symm.trans h)) ▸ (σ z).property
  intro m
  let z : Q.edge := ⟨v,m⟩
  exact ⟨_,(D.matching (σ.symm z)).trans (congrArg (fun w : Q.edge => D.right w.val)
    (σ.apply_symm_apply z))⟩

def graph : SimpleGraph D.Nodes where
  Adj u v := (∃ g : G, g • D.x = u ∧ g • D.y = v) ∨ (∃ g : G, g • D.x = v ∧ g • D.y = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro u (⟨g,rfl,h⟩|⟨g,rfl,h⟩) <;>
      exact D.separate 1 ((one_smul _ _).trans (MulAction.injective g h.symm))⟩

lemma base : D.graph.Adj D.x D.y := .inl ⟨1,one_smul _ _,one_smul _ _⟩
lemma translate (a : G) {u v} (h : D.graph.Adj u v) : D.graph.Adj (a • u) (a • v) := by
  rcases h with ⟨g,rfl,rfl⟩|⟨g,rfl,rfl⟩
  · exact .inl ⟨a*g,mul_smul _ _ _,mul_smul _ _ _⟩
  exact .inr ⟨a*g,mul_smul _ _ _,mul_smul _ _ _⟩
lemma action : Preserves D.graph G := by
  intro g u v
  refine ⟨D.translate g, fun h => ?_⟩
  simpa only [inv_smul_smul] using D.translate g⁻¹ h

def accessible : Subgroup G where
  carrier := {g | ∀ w : G, D.graph.Reachable (w • D.x) ((w*g) • D.x)}
  one_mem' w := by rw [mul_one]
  mul_mem' {g h} a b w := by rw [← mul_assoc];exact (a w).trans (b (w*g))
  inv_mem' {g} a w := by simpa only [inv_mul_cancel_right] using (a (w*g⁻¹)).symm

lemma connected : D.graph.Connected := by
  have t : ∀ g, g ∈ D.accessible := by
    apply D.gen
    · intro a w
      rw [mul_smul,(D.fixX _).mpr ⟨a,rfl⟩]
    intro b w
    have e := (D.translate (w * D.right b) D.base).reachable
    rw [mul_smul w _ D.y,(D.fixY _).mpr ⟨b,rfl⟩] at e
    exact (D.translate w D.base).reachable.trans e.symm
  have p (g : G) : D.graph.Reachable D.x (g • D.x) := by
    simpa only [one_mul,one_smul] using t g 1
  have all (v : D.Nodes) : D.graph.Reachable D.x v := by
    rcases v with v|v
    · obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
      have u := p g
      change D.graph.Reachable D.x (Sum.inl ↑(g*1)) at u
      rwa [mul_one] at u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective v
    have u := (p g).trans (D.translate g D.base).reachable
    change D.graph.Reachable D.x (Sum.inr ↑(g*1)) at u
    rwa [mul_one] at u
  let _ : Nonempty D.Nodes := ⟨D.x⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

lemma faithful (rig : Faithful P Q σ) : FaithfulSMul G D.Nodes := by
  let K := (toPermHom G D.Nodes).ker
  have t {g : G} (m : g ∈ K) (z : D.Nodes) : g • z = z :=
    DFunLike.congr_fun (show toPermHom G D.Nodes g = 1 from m) z
  have e := rig (K.comap D.left) (K.comap D.right) inferInstance inferInstance
    (fun u m => (D.tipX u).mp (t m _)) (fun v m => (D.tipY v).mp (t m _))
    (fun z => by rw [mem_comap,mem_comap,D.matching])
  constructor
  intro u v h
  have m : v⁻¹*u ∈ K := by
    change toPermHom G D.Nodes (v⁻¹*u) = 1
    rw [map_mul,map_inv,inv_mul_eq_one]
    exact Equiv.Perm.ext (fun z => (h z).symm)
  obtain ⟨a,p⟩ := (D.fixX _).mp (t m _)
  have f : a ∈ K.comap D.left := by rw [mem_comap,p];exact m
  rw [e,mem_bot] at f
  rw [f,map_one,eq_comm,inv_mul_eq_one] at p
  exact p.symm

def arc (a : P.edge) : GS.edge G D.x D.y :=
  ⟨D.left a.val,mem_stabilizer_iff.mpr ((D.fixX _).mpr ⟨_,rfl⟩),mem_stabilizer_iff.mpr
    ((D.tipX _).mpr a.property)⟩

theorem arc_order : Nat.card (GS.edge G D.x D.y) = Nat.card P.edge := by
  refine Nat.card_congr (Equiv.ofBijective D.arc ⟨fun _ _ h =>
    Subtype.ext (D.linj (congrArg Subtype.val h)),?_⟩).symm
  rintro ⟨g,f,t⟩
  obtain ⟨a,rfl⟩ := (D.fixX g).mp (mem_stabilizer_iff.mp f)
  exact ⟨⟨a,(D.tipX a).mp (mem_stabilizer_iff.mp t)⟩,rfl⟩

end Completion

end Amalgam
end
end GS
