module

public import PSV.CosetOrigin

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
set_option maxHeartbeats 1100000
universe u v w
noncomputable section
namespace Converse
variable {d n : ℕ} {L : Subgroup (Equiv.Perm (Fin d))}
variable {X : Type} [Group X]
variable {C : Subgroup X} {σ : C ≃* C} {G : Type v} [Group G]
  {V : Type u} [MulAction G V]
namespace Origin
variable {r : Realisation C σ G} (O : Origin r V)

lemma reverse (g : G) : (g*r.s) • O.tip = g • O.o := by
  rw [tip,mul_smul,← mul_smul r.s,r.sq,one_smul]

def graph : SimpleGraph V where
  Adj x y := ∃ g : G, g • O.o = x ∧ g • O.tip = y
  symm := ⟨by
    rintro x y ⟨g,rfl,rfl⟩
    exact ⟨g*r.s,mul_smul _ _ _,O.reverse g⟩⟩
  loopless := ⟨by
    rintro x ⟨g,rfl,h⟩
    exact O.distinct (MulAction.injective g h)⟩

lemma base_arc : O.graph.Adj O.o O.tip := ⟨1,one_smul _ _,one_smul _ _⟩

lemma translate (a : G) {x y : V} (h : O.graph.Adj x y) :
    O.graph.Adj (a • x) (a • y) := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact ⟨a*g,mul_smul _ _ _,mul_smul _ _ _⟩

lemma preserves : Preserves O.graph G := by
  intro g x y
  refine ⟨O.translate g, fun h => ?_⟩
  simpa only [inv_smul_smul] using O.translate g⁻¹ h

lemma arc_transitive {x y z t : V} (h : O.graph.Adj x y) (k : O.graph.Adj z t) :
    ∃ a : G, a • x = z ∧ a • y = t := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨b*g⁻¹,by rw [mul_smul,inv_smul_smul],by rw [mul_smul,inv_smul_smul]⟩

/-- Uniform reachability from every translate gives a subgroup without
any choice of paths or of words in the generators. -/
def accessible : Subgroup G where
  carrier := {g | ∀ w : G, O.graph.Reachable (w • O.o) ((w*g) • O.o)}
  one_mem' w := by rw [mul_one]
  mul_mem' {g h} a b w := by rw [← mul_assoc];exact (a w).trans (b (w*g))
  inv_mem' {g} a w := by simpa only [inv_mul_cancel_right] using (a (w*g⁻¹)).symm

lemma connected : O.graph.Connected := by
  have t : ∀ g, g ∈ O.accessible := by
    apply r.gen
    · intro a w
      rw [mul_smul,O.fixes]
    intro w
    rw [mul_smul]
    exact (O.translate w O.base_arc).reachable
  have all (x : V) : O.graph.Reachable O.o x := by
    obtain ⟨g,rfl⟩ := O.moves x
    simpa only [one_mul,one_smul] using t g 1
  let _ : Nonempty V := ⟨O.o⟩
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

end Origin
end Converse
end
end PSV
