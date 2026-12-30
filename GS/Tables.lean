module

public import GS.Ultra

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

variable (B : S.Parts)

def code (a : S.keep B) (i : ℕ) : B i := by
  classical
  exact if t : S.rep a.val i ∈ B i then ⟨_,t⟩ else 1

lemma coded (a : S.keep B) : ∀ᶠ i in along, (S.code B a i).val = S.rep a.val i :=
  (S.in_keep.mp a.property).mono fun i t => by simp [code,t]

lemma separates (a b : S.keep B) (h : ∀ᶠ i in along, S.code B a i = S.code B b i) : a = b := by
  apply Subtype.ext
  apply S.rep_eq.mp
  filter_upwards [h,S.coded B a,S.coded B b] with i t u v
  rw [← u,← v,t]

theorem keep_bound {k : ℕ} (size : ∀ᶠ i in along, Finite (B i) ∧ Nat.card (B i) ≤ k) :
    Finite (S.keep B) ∧ Nat.card (S.keep B) ≤ k :=
  bound_test _ (S.separates B) size

theorem keep_isos [Finite (S.keep B)] :
    ∀ᶠ i in along, ∃ e : S.keep B ≃* B i, ∀ a, (e a).val = S.rep a.val i := by
  have onto : ∀ᶠ i in along, Function.Surjective (fun a => S.code B a i) := by
    by_contra n
    have z := une.mpr n
    have bad : ∀ᶠ i in along, ∃ b : B i, ∀ a, S.code B a i ≠ b := by
      filter_upwards [z] with i hi
      simpa only [Function.Surjective,not_forall,not_exists] using hi
    obtain ⟨b,t⟩ := uchoose bad
    let g : S.Seq := fun i => (b i).val
    let a : S.keep B := ⟨S.cls g,S.mk_keep.mpr (Eventually.of_forall fun i => (b i).property)⟩
    obtain ⟨i,u,v,w⟩ := (t.and ((S.coded B a).and (S.rep_mk g))).exists
    exact u a (Subtype.ext (v.trans w))
  have mult : ∀ᶠ i in along, ∀ a b, S.code B (a*b) i = S.code B a i * S.code B b i := by
    simp only [eventually_all]
    intro a b
    filter_upwards [S.coded B a,S.coded B b,S.coded B (a*b),S.rep_mul a.val b.val]
      with i u v w t
    exact Subtype.ext (w.trans (t.trans (congrArg₂ (· * ·) u v).symm))
  filter_upwards [onto,finite_test _ (S.separates B),mult,eventually_all.mpr (S.coded B)]
    with i onto' inj mul eq
  let e := Equiv.ofBijective (fun a => S.code B a i) ⟨inj,onto'⟩
  exact ⟨{e with map_mul' := mul},eq⟩

lemma table [Finite (S.keep B)] :
    ∀ᶠ i in along, Nat.card (S.keep B) = Nat.card (B i) :=
  (S.keep_isos B).mono (fun _ ⟨e,_⟩ => Nat.card_congr e.toEquiv)

lemma membership (B : S.Parts) (a : S.Q) :
    ∀ᶠ i in along, a ∈ S.keep B ↔ S.rep a i ∈ B i := by
  by_cases t : a ∈ S.keep B
  · exact (S.in_keep.mp t).mono (fun _ k => iff_of_true t k)
  exact (une.mpr (mt ((S.in_keep (B := B) (a := a)).mpr) t)).mono (fun _ k => iff_of_false t k)

def front (x : Node d) (t : ℕ) : S.Parts :=
  fun i => ballKernel (tree d) (S.term i).A x ((S.term i).r-t)

def level (x : Node d) (t : ℕ) : S.Parts :=
  fun i => Layer (tree d) (S.term i).A c.2.2.val (S.term i).r x t

def F (x : Node d) (t : ℕ) := S.keep (S.front x t)
def W (x : Node d) (t : ℕ) := S.keep (S.level x t)

lemma far (t : ℕ) : ∀ᶠ i in along, t ≤ (S.term i).r :=
  (late t).mono fun i hi => hi.trans ((Nat.le_add_right i 4).trans (S.big i).1)

lemma front_bound (x : Node d) (t : ℕ) :
    Finite (S.F x t) ∧ Nat.card (S.F x t) ≤ rateBase (cap d) h ^ (t+1) := by
  apply S.keep_bound
  filter_upwards [S.far t] with i hi
  have hr := (S.big i).1
  have b := (S.term i).D.geometric S.br (S.term i).L (by omega) index_ne_zero (S.term i).idx x
    (Nat.sub_le (S.term i).r t)
  rw [show (S.term i).r+1-((S.term i).r-t) = t+1 by omega] at b
  exact ⟨(S.term i).D.finite_ball _ _,b⟩

instance f_fin (x : Node d) (t : ℕ) : Finite (S.F x t) := (S.front_bound x t).1

lemma W_F (x : Node d) (t : ℕ) : S.W x t ≤ S.F x t :=
  S.keep_le ((S.far t).mono fun i hi => (S.term i).D.layer_ball hi)

instance w_fin (x : Node d) (t : ℕ) : Finite (S.W x t) := finSub (S.W_F x t)

variable {x y : Node d}

lemma F_le (b : (tree d).dist y x + i ≤ j) : S.F x i ≤ S.F y j := by
  apply S.keep_le
  filter_upwards [S.far j] with n hn
  exact (S.term n).D.ball_le (by rw [dist_comm]; omega :
    (tree d).dist x y + ((S.term n).r-j) ≤ (S.term n).r-i)

lemma W_le (b : (tree d).dist y x + i ≤ j) : S.W x i ≤ S.W y j :=
  S.keep_le (Eventually.of_forall fun n => (S.term n).D.layers_from b)

lemma invisible {z : S.Q} (a : z ∈ S.F x t) (v : Node d) :
    ∀ᶠ n in along, S.rep z n • v = v := by
  filter_upwards [S.in_keep.mp a,S.far ((tree d).dist x v + t)] with n m h
  exact (in_ball.mp m).2 v (by omega)

end Series
end
end GS
