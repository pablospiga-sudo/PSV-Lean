module

public import PSV.Chosen

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {d : ℕ} {G : Type v} [Group G] [MulAction G (Node d)]
variable {X : Subgroup G} {r b g : G} {y : Node d}
local notation "o" => root d

def generatedBy (X : Subgroup G) (r : G) := Subgroup.closure (insert r (X : Set G))
lemma generator (X : Subgroup G) (r : G) : r ∈ generatedBy X r :=
  subset_closure (Set.mem_insert _ _)
lemma generators (X : Subgroup G) (r : G) : X ≤ generatedBy X r :=
  fun _ m => subset_closure (Set.mem_insert_of_mem _ m)

structure TreeEdge (X : Subgroup G) (r : G) (y : Node d) : Prop where
  act : Preserves (tree d) G
  edge : (tree d).Adj o y
  fix : X ≤ stabilizer G o
  go : r • o = y
  back : r • y = o
  fold : ∀ b ∈ X, b • y = y → r*b*r ∈ X

def rises (x z : Node d) := z.val.length = x.val.length+1
lemma falls {x z : Node d} (e : (tree d).Adj x z) (n : ¬ rises x z) :
    z.val = x.val.tail := by
  obtain ⟨a,h|h⟩ := e
  · exact (n (by simp [rises,h])).elim
  rw [h,List.tail_cons]

inductive Route (X : Subgroup G) (r : G) (d : ℕ) [MulAction G (Node d)] : G → Prop
  | start {g : G} (m : g ∈ X) : Route X r d g
  | step {g b : G} (t : Route X r d g) (m : b ∈ X)
      (u : rises (g • root d) ((g*r) • root d)) : Route X r d (g*r*b)

lemma Route.post (t : Route X r d g) (m : b ∈ X) : Route X r d (g*b) := by
  cases t with
  | start l => exact .start (mul_mem l m)
  | step h k u => rw [mul_assoc];exact .step h (mul_mem k m) u

lemma Route.inside (t : Route X r d g) : g ∈ generatedBy X r := by
  induction t with
  | start h => exact generators _ _ h
  | step _ m _ ih => exact mul_mem (mul_mem ih (generator _ _)) (generators _ _ m)

namespace TreeEdge
variable (F : TreeEdge X r y)
include F

lemma adjacent (g : G) : (tree d).Adj (g • o) ((g*r) • o) := by
  rw [mul_smul,F.go]
  exact (F.act _ _ _).mp F.edge

lemma next (t : Route X r d g) : Route X r d (g*r) := by
  by_cases u : rises (g • o) ((g*r) • o)
  · simpa only [mul_one] using Route.step t X.one_mem u
  have v := falls (F.adjacent g) u
  cases t with
  | start m =>
    rw [mem_stabilizer_iff.mp (F.fix m)] at v
    exact ((F.adjacent g).ne ((mem_stabilizer_iff.mp (F.fix m)).trans (Subtype.ext v.symm))).elim
  | @step a b p m f =>
    have h := mem_stabilizer_iff.mp (F.fix m)
    have w := falls (F.adjacent a).symm (by unfold rises at *;omega)
    rw [mul_smul (a*r) b,h,← w] at v
    have e : (a*r*b*r) • o = a • o := Subtype.ext v
    rw [mul_smul,F.go,mul_smul,mul_smul] at e
    have k : b • y = y :=
      (MulAction.injective r) (((MulAction.injective a) e).trans F.back.symm)
    rw [mul_assoc a r, mul_assoc a]
    exact p.post (F.fold b m k)

lemma route (m : g ∈ generatedBy X r) : Route X r d g := by
  unfold generatedBy at m
  induction m using Subgroup.closure_induction_right with
  | one => exact .start (one_mem _)
  | mul_right _ _ b h t =>
    rcases Set.mem_insert_iff.mp h with e|h
    · subst b; exact F.next t
    exact t.post h
  | mul_inv_cancel a _ b h t =>
    rcases Set.mem_insert_iff.mp h with e|h
    · subst b
      have l := F.fold 1 (one_mem _) (one_smul _ _)
      simpa [mul_assoc] using (F.next t).post (X.inv_mem l)
    exact t.post (X.inv_mem h)

lemma low (m : g ∈ generatedBy X r) (u : (g • o).val.length = 0) : g ∈ X := by
  cases F.route m with
  | start l => exact l
  | step h k f =>
    rw [mul_smul,mem_stabilizer_iff.mp (F.fix k)] at u
    unfold rises at f
    omega

lemma vertex (m : g ∈ generatedBy X r) (h : g • o = o) : g ∈ X :=
  F.low m (by rw [h];rfl)

lemma star : (tree d).neighborSet o ∩ sweep (generatedBy X r) o = sweep X y := by
  ext z
  constructor
  · rintro ⟨e,g,h,rfl⟩
    change (tree d).Adj o (g • o) at e
    have u : (g • o).val.length = 1 := by
      obtain ⟨a,h|h⟩ := e
      · rw [h];rfl
      simp [root] at h
    cases F.route h with
    | start l => rw [mem_stabilizer_iff.mp (F.fix l)] at u; contradiction
    | @step a b t m f =>
      rw [mul_smul,mem_stabilizer_iff.mp (F.fix m)] at u
      exact ⟨a,F.low t.inside (by unfold rises at f;omega),by
        rw [mul_smul,mem_stabilizer_iff.mp (F.fix m),mul_smul,F.go]⟩
  rintro ⟨b,h,rfl⟩
  have j := (F.act b _ _).mp F.edge
  rw [mem_stabilizer_iff.mp (F.fix h)] at j
  exact ⟨j,b*r,mul_mem (generators _ _ h) (generator _ _),by rw [mul_smul,F.go]⟩
end TreeEdge

end
end PSV
