module

public import GS.LimitRank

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

def orb (x : Node d) (z : S.D) := {w : S.D | ∃ a ∈ S.HH, a.1 x = x ∧ a.2 z = w}

lemma orb_fin (x : Node d) (z : S.D) : (S.orb x z).Finite := by
  obtain ⟨i,m⟩ := (S.at_F x).mp z.property
  apply (Set.Finite.preimage (f := fun b : S.D => b.val) Subtype.val_injective.injOn
    (Set.finite_coe_iff.mpr (inferInstance : Finite (S.F x i)))).subset
  rintro _ ⟨a,u,e,rfl⟩
  have t := (S.act_named u x i z).1.mp m
  rw [e] at t
  exact t

def classSet (x : Node d) (z : S.D) (n : ℕ) :=
  {b | ∃ g ∈ stabilizer (S.term n).G x, g*S.rep z.val n*g⁻¹ = b}

theorem orbit_table (x : Node d) (z : S.D) :
    ∀ᶠ n in along, S.classSet x z n = (fun w : S.D => S.rep w.val n) '' S.orb x z := by
  have ex : ∀ᶠ n in along, ∀ w ∈ S.orb x z, S.rep w.val n ∈ S.classSet x z n := by
    apply (eventually_all_finite (S.orb_fin x z)).mpr
    rintro w ⟨a,⟨g,r,_⟩,e,b⟩
    have q := (S.transfer r (.inr (z,w))).mp b
    exact (q.and (r.1 x)).mono fun i t =>
      ⟨g i,mem_stabilizer_iff.mpr (t.2.trans e),t.1⟩
  have rev : ∀ᶠ n in along, ∀ g : (S.term n).G, g • x = x →
      ∃ w ∈ S.orb x z, S.rep w.val n = g*S.rep z.val n*g⁻¹ := by
    by_contra f
    have b := une.mpr f
    simp only [not_forall] at b
    obtain ⟨g,m⟩ := uchoose b
    have u : S.Moves g x x := m.mono fun _ t => t.1
    obtain ⟨a,r⟩ := S.realize u
    have h := (S.transfer r (.inr (z,a.2 z))).mp rfl
    obtain ⟨i,k,q⟩ := (m.and h).exists
    exact k.2 ⟨_,⟨a,S.all_mem r,S.mv_only (r.1 x) u,rfl⟩,Eq.symm q⟩
  filter_upwards [ex,rev] with n a b
  apply Set.Subset.antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact b g (mem_stabilizer_iff.mp hg)
  rintro _ ⟨w,hw,rfl⟩
  exact a w hw

theorem small_orbits (x : Node d) (z : S.D) {m : ℕ} (hm : 1 ≤ m)
    (b : (S.orb x z).ncard ≤ m) :
    z.val ∈ S.F x (constant (cap d) h * (1 + Nat.log 2 m)) := by
  obtain ⟨t,l⟩ := (S.at_F x).mp z.property
  apply S.in_keep.mpr
  filter_upwards [S.orbit_table x z,S.in_keep.mp l,S.far (t+1)] with n e v r
  let T := S.term n
  have k : S.rep z.val n ∈ ballKernel (tree d) T.A x 1 :=
    ball_sub (show 1 ≤ (S.term n).r-t by omega) v
  have size : cl (stabilizer T.G x) (S.rep z.val n) ≤ m := by
    rw [cl_is_class]
    change Nat.card ↥(S.classSet x z n) ≤ m
    rw [Nat.card_coe_set_eq]
    rw [e]
    exact (Set.ncard_image_le (S.orb_fin x z)).trans b
  exact (T.D.lemma_2_2 S.br T.L (show 2 ≤ (S.term n).r by have := (S.big n).1;omega) index_ne_zero T.idx x).2 m hm
    |>.1 <| Subgroup.subset_closure ⟨k,size⟩

def Active (x : Node d) (K : Subgroup S.Pair) :=
  ∀ y w, (tree d).Adj x y → (tree d).Adj x w → ∃ a ∈ K, a.1 x = x ∧ a.1 y = w

def fixed (z : S.D) : Subgroup S.Pair := S.HH ⊓
  (stabilizer (Equiv.Perm S.D) z).comap (MonoidHom.snd _ _)

include S in
lemma star_finite (x : Node d) : ((tree d).neighborSet x).Finite := by
  obtain ⟨_,_,⟨l⟩⟩ := (S.term 0).D.label x
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ l.symm)

lemma star_transfer (x : Node d) (z : S.D) (m : S.Active x (S.fixed z)) :
    ∀ᶠ i in along, StarTransitiveAt (tree d)
      (normalizer (zpowers (S.rep z.val i) : Set (S.term i).G)) x := by
  have t : ∀ᶠ i in along, ∀ y ∈ (tree d).neighborSet x, ∀ w ∈ (tree d).neighborSet x,
      ∃ g : (S.term i).G, g ∈ normalizer (zpowers (S.rep z.val i) : Set (S.term i).G) ∧
        g • x = x ∧ g • y = w := by
    apply (eventually_all_finite (S.star_finite x)).mpr
    intro y hy
    apply (eventually_all_finite (S.star_finite x)).mpr
    intro w hw
    obtain ⟨a,⟨⟨g,r,_⟩,k⟩,b,e⟩ := m y w hy hw
    have h := (S.transfer r (.inr (z,z))).mp (show a.2 z = z from k)
    filter_upwards [h,r.1 x,r.1 y] with i q u v
    refine ⟨g i,centralizer_le_normalizer _ (mem_centralizer_iff.mpr ?_),u.trans b,v.trans e⟩
    have c : Commute (g i) (S.rep z.val i) := mul_inv_eq_iff_eq_mul.mp q
    rintro _ ⟨l,rfl⟩
    exact (c.zpow_right l).symm
  exact t.mono fun _ h y w hy hw => h y hy w hw

theorem common_fixed {x y : Node d} (e : (tree d).Adj x y) (z : S.D)
    (l : S.Active x (S.fixed z)) (r : S.Active y (S.fixed z)) : z = 1 := by
  obtain ⟨i,m⟩ := (S.at_F x).mp z.property
  apply Subtype.ext
  apply S.rep_eq.mp
  filter_upwards [S.star_transfer x z l,S.star_transfer y z r,S.invisible m x,
    S.invisible m y,S.rep_one] with n a b u v t
  have k := propagation (biregular_tree d).connected (S.term n).D.act e (zpowers (S.rep z.val n))
    (zpowers_le.mpr ⟨mem_stabilizer_iff.mpr u,mem_stabilizer_iff.mpr v⟩) a b
  exact (mem_bot.mp (k ▸ mem_zpowers (S.rep z.val n))).trans t.symm

theorem fixed_lists {x y : Node d} (e : (tree d).Adj x y) (z : S.D)
    (U V : Set S.Pair) (u : U ⊆ S.HH) (v : V ⊆ S.HH)
    (a : S.Active x (Subgroup.closure U)) (b : S.Active y (Subgroup.closure V))
    (f : ∀ g ∈ U ∪ V, g.2 z = z) : z = 1 := by
  have p : Subgroup.closure U ≤ S.fixed z :=
    (Subgroup.closure_le _).mpr (fun g h => ⟨u h,f g (.inl h)⟩)
  have q : Subgroup.closure V ≤ S.fixed z :=
    (Subgroup.closure_le _).mpr (fun g h => ⟨v h,f g (.inr h)⟩)
  apply S.common_fixed e z
  · intro j k l r
    obtain ⟨g,m,t⟩ := a j k l r
    exact ⟨g,p m,t⟩
  intro j k l r
  obtain ⟨g,m,t⟩ := b j k l r
  exact ⟨g,q m,t⟩

end Series
end
end GS
