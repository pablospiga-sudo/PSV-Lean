module

public import GS.Diagonal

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

def exactAt (B : S.Parts) (t : Finset S.Test) (n : ℕ) :=
  (∃ x y, Sum.inl (x,y) ∈ t) → (S.extendsTo B t ↔ S.listed B t n)

lemma exact_tests (B : S.Parts) (t : Finset S.Test) : ∀ᶠ n in along, S.exactAt B t n := by
  by_cases a : ∃ x y, Sum.inl (x,y) ∈ t
  · have e := S.extension B t a
    by_cases b : S.extendsTo B t
    · exact (e.mp b).mono fun _ m _ => iff_of_true b m
    exact (une.mpr (mt e.mpr b)).mono fun _ m _ => iff_of_false b m
  exact Eventually.of_forall fun _ h => (a h).elim

def perfect (B : S.Parts) (n : ℕ) :=
  ∃ e : S.keep B ≃* B n, ∀ a, (e a).val = S.rep a.val n

def diagram (x : Node d) (i : ℕ) (z : S.D) (n : ℕ) :=
  S.perfect (S.front x i) n ∧ S.perfect (S.level x i) n ∧
  (z.val ∈ S.F x i ↔ S.rep z.val n ∈ S.front x i n) ∧
  (z.val ∈ S.W x i ↔ S.rep z.val n ∈ S.level x i n)

/-- One ordinary subsequence, for both lists and for all labelled diagrams. -/
theorem stable : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ x i z, ∀ᶠ n in atTop, S.diagram x i z (φ n)) ∧
    (∀ t, ∀ᶠ n in atTop, S.exactAt S.all t (φ n) ∧ S.exactAt S.small t (φ n)) := by
  let P : (Node d × ℕ × S.D) ⊕ Finset S.Test → ℕ → Prop
    | .inl (x,i,z) => S.diagram x i z
    | .inr t => fun n => S.exactAt S.all t n ∧ S.exactAt S.small t n
  have E : ∀ k, ∀ᶠ n in along, P k n := by
    rintro (⟨x,i,z⟩|t)
    · let _ : Finite (S.keep (S.front x i)) := S.f_fin x i
      let _ : Finite (S.keep (S.level x i)) := S.w_fin x i
      exact (S.keep_isos _).and ((S.keep_isos _).and
        ((S.membership _ z.val).and (S.membership _ z.val)))
    exact (S.exact_tests _ t).and (S.exact_tests _ t)
  obtain ⟨φ,m,k⟩ := extract P E
  exact ⟨φ,m,fun x i z => k (.inl (x,i,z)),fun t => k (.inr t)⟩

lemma act_named {a : S.Pair} (m : a ∈ S.HH) (x : Node d) (t : ℕ) (z : S.D) :
    (z.val ∈ S.F x t ↔ (a.2 z).val ∈ S.F (a.1 x) t) ∧
    (z.val ∈ S.W x t ↔ (a.2 z).val ∈ S.W (a.1 x) t) := by
  obtain ⟨g,b,_⟩ := m
  have inv := S.realize_inv b
  have f : S.Moves g⁻¹ (a.1 x) x := S.mv_inv (b.1 x)
  have e := inv.2 (a.2 z)
  change _ = (a.2.symm (a.2 z)).val at e
  rw [Equiv.symm_apply_apply] at e
  refine ⟨⟨fun u => ?_,fun u => ?_⟩,⟨fun u => ?_,fun u => ?_⟩⟩
  · rw [← b.2]; exact S.act_F (b.1 x) u
  · rw [← e]; exact S.act_F f u
  · rw [← b.2]; exact S.act_W (b.1 x) u
  rw [← e]; exact S.act_W f u

lemma root_test (x : Node d) (t j : ℕ) (h : (tree d).dist (root d) x + t ≤ j)
    (a b : S.Pair) (v : ∀ y ∈ disk (root d) j, a.1 y = b.1 y)
    (w : ∀ z : S.D, z.val ∈ S.F (root d) j → a.2 z = b.2 z) :
    (∀ y ∈ disk x t, a.1 y = b.1 y) ∧ (∀ z : S.D, z.val ∈ S.F x t → a.2 z = b.2 z) := by
  refine ⟨fun y k => v y ?_,fun z m => w z (S.F_le h m)⟩
  exact (biregular_tree d).connected.dist_triangle.trans
    ((Nat.add_le_add_left (show (tree d).dist x y ≤ t from k) _).trans h)

lemma strict_ball (x : Node d) (j : ℕ) :
    ∃ a ∈ S.AA, (∀ y ∈ disk x j, a.1 y = y) ∧ ∃ z ∈ disk x (j+2), a.1 z ≠ z := by
  have e : ∀ᶠ n in along, ∃ z ∈ disk x (j+2), ∃ g ∈ (S.term n).A,
      (∀ y ∈ disk x j, g • y = y) ∧ g • z ≠ z := by
    filter_upwards [S.far j] with n hn
    let T := S.term n
    obtain ⟨y,e⟩ := T.D.near T.L x
    obtain ⟨g,m,b⟩ := ng_exists (T.D.dd_strict T.L e hn).not_ge
    have ne : g ∉ ballKernel (tree d) T.A x (j+2) :=
      fun h => b ⟨ball_sub (Nat.le_succ _) h,
        T.D.ball_le (by rw [dist_eq_one_iff_adj.mpr e];omega) h⟩
    obtain ⟨z,l,w⟩ : ∃ z, (tree d).dist x z ≤ j+2 ∧ g • z ≠ z := by
      by_contra! contra
      exact ne (in_ball.mpr ⟨m.1.1,contra⟩)
    exact ⟨z,l,g,m.1.1,(in_ball.mp m.1).2,w⟩
  obtain ⟨z,hz,t⟩ := (Ultrafilter.eventually_exists_mem_iff (S.disk_fin _ _)).mp e
  obtain ⟨g,k⟩ := uchoose (P := fun i g => g ∈ (S.term i).A ∧
    (∀ y ∈ disk x j, g • y = y) ∧ g • z ≠ z) t
  have mv (y) (hy : y ∈ disk x j) : S.Moves g y y := k.mono fun _ h => h.2.1 y hy
  obtain ⟨a,u⟩ := S.realize (mv x (by simp [disk]))
  refine ⟨a,⟨g,u,k.mono fun _ h => h.1⟩,fun y h => S.mv_only (u.1 _) (mv y h),z,hz,?_⟩
  obtain ⟨_,q,s⟩ := (k.and (u.1 z)).exists
  exact fun E => q.2.2 (s.trans E)

end Series
end
end GS
