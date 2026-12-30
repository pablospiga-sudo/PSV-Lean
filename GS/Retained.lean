module

public import GS.Tables

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter
noncomputable section

def exhaust {G : Type v} [Group G] (f : ℕ → Subgroup G) (m : Monotone f) : Subgroup G where
  carrier := {a | ∃ i, a ∈ f i}
  one_mem' := ⟨0,one_mem _⟩
  mul_mem' := by
    rintro a b ⟨i,u⟩ ⟨j,v⟩
    exact ⟨max i j,mul_mem (m (le_max_left _ _) u) (m (le_max_right _ _) v)⟩
  inv_mem' := by rintro a ⟨i,h⟩; exact ⟨i,inv_mem h⟩

lemma fit {X : Type v} (P : X → ℕ → Prop) (m : ∀ a i j, i ≤ j → P a i → P a j)
    (s : Set X) (fs : s.Finite) (h : ∀ a ∈ s, ∃ i, P a i) : ∃ i, ∀ a ∈ s, P a i := by
  induction s,fs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨i,u⟩ := h a (Set.mem_insert _ _)
    obtain ⟨j,v⟩ := ih (fun b hb => h b (Set.mem_insert_of_mem _ hb))
    refine ⟨max i j,?_⟩
    rintro b (rfl|hb)
    · exact m _ _ _ (le_max_left _ _) u
    exact m _ _ _ (le_max_right _ _) (v _ hb)

variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c)
namespace Series
variable {x y : Node d} {a b : S.Q}

lemma fm (x : Node d) : Monotone (S.F x) :=
  fun _ _ b => S.F_le (by simpa using b)
lemma wm (x : Node d) : Monotone (S.W x) :=
  fun _ _ b => S.W_le (by simpa using b)

def D := exhaust (S.F (root d)) (S.fm _)
def space := exhaust (S.W (root d)) (S.wm _)

theorem at_F (x : Node d) : a ∈ S.D ↔ ∃ i, a ∈ S.F x i := by
  constructor
  · rintro ⟨i,m⟩
    exact ⟨_,S.F_le (x := root d) (y := x) (i := i) le_rfl m⟩
  rintro ⟨i,m⟩
  exact ⟨_,S.F_le (x := x) (y := root d) (i := i) le_rfl m⟩

theorem at_W (x : Node d) : a ∈ S.space ↔ ∃ i, a ∈ S.W x i := by
  constructor
  · rintro ⟨i,m⟩
    exact ⟨_,S.W_le (x := root d) (y := x) (i := i) le_rfl m⟩
  rintro ⟨i,m⟩
  exact ⟨_,S.W_le (x := x) (y := root d) (i := i) le_rfl m⟩

lemma F_D (x : Node d) (t : ℕ) : S.F x t ≤ S.D := fun _ h => (S.at_F x).mpr ⟨t,h⟩
lemma W_space (x : Node d) (t : ℕ) : S.W x t ≤ S.space := fun _ h => (S.at_W x).mpr ⟨t,h⟩

lemma space_D : S.space ≤ S.D := by
  rintro _ ⟨i,m⟩
  exact S.F_D _ _ (S.W_F _ i m)

instance count : Countable S.D := by
  have t : (S.D : Set S.Q) = ⋃ i, (S.F (root d) i : Set S.Q) := by
    ext a
    rw [Set.mem_iUnion]
    exact S.at_F _
  change Countable ↥(S.D : Set S.Q)
  rw [Set.countable_coe_iff,t]
  exact Set.countable_iUnion fun i => Set.countable_coe_iff.mp
    (inferInstance : Countable (S.F (root d) i))

theorem locally_finite (x : Node d) (s : Set S.Q) (fs : s.Finite) (h : s ⊆ S.D) :
    ∃ t, s ⊆ S.F x t ∧ Finite (S.F x t) := by
  obtain ⟨t,b⟩ := fit (fun a i => a ∈ S.F x i) (fun _ _ _ e m => S.fm x e m)
    s fs (fun _ m => (S.at_F x).mp (h m))
  exact ⟨t,fun _ => b _,inferInstance⟩

theorem vector : Elementary c.2.2.val S.space := by
  constructor
  · rintro a ⟨i,m⟩
    apply mem_centralizer_iff.mpr
    rintro b ⟨j,k⟩
    apply S.rep_eq.mp
    filter_upwards [S.far (i+j+3),S.in_keep.mp m,S.in_keep.mp k,
      S.rep_mul b a,S.rep_mul a b] with n hn u v p q
    rw [p,q]
    exact mem_centralizer_iff.mp ((S.term n).D.cross hn _ _ u) _ v
  rintro a ⟨i,m⟩
  have t : S.cls (S.rep a ^ c.2.2.val) = S.cls 1 := by
    apply S.same.mpr
    filter_upwards [S.far (2*i+3),S.in_keep.mp m] with n hn u
    exact (S.term n).D.exponent hn u
  rwa [map_pow,repr,map_one] at t

lemma elementary (x : Node d) (t : ℕ) : Elementary c.2.2.val (S.W x t) :=
  ⟨(S.W_space x t).trans (S.vector.central.trans (centralizer_le (S.W_space x t))),
    fun a m => S.vector.power a (S.W_space x t m)⟩

theorem dimensions (x : Node d) (t : ℕ) :
    t/2+1 ≤ (S.elementary x t).dim ∧
    (S.elementary x t).dim ≤ Nat.clog 2 (rateBase (cap d) h) * (t+1) := by
  let _ := Fact.mk S.prime
  let _ : Finite (S.keep (S.level x t)) := S.w_fin x t
  obtain ⟨n,k,r⟩ := ((S.table (S.level x t)).and (S.far (2*t+3))).exists
  have eq : (S.elementary x t).dim = ((S.term n).D.elementary x c.2.2.val r).dim := by
    let _ := (S.term n).D.layer_finite x (by omega : t ≤ (S.term n).r) c.2.2.val
    apply Nat.pow_right_injective S.prime.one_lt
    dsimp only
    rw [← Elementary.size,← Elementary.size]
    exact k
  rw [eq]
  exact (S.term n).D.rank S.br (S.term n).L (by have := (S.big n).1;omega) (S.term n).P index_ne_zero (S.term n).idx x r

end Series
end
end GS
