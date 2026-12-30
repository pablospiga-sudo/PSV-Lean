module

public import GS.LimitPair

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
open Topology TopologicalSpace

def represents (a : S.H₀) := {g : S.Seq |
  S.Realizes g (S.pick a) ∧ ∀ᶠ i in along, g i ∈ S.small i}

lemma has_rep (a : S.H₀) : (S.represents a).Nonempty := (S.picked a).1

def treeRep (a : S.H₀) := (S.has_rep a).choose

lemma tree_spec (a : S.H₀) : S.Realizes (S.treeRep a) (S.pick a) ∧
    ∀ᶠ i in along, S.treeRep a i ∈ S.small i := (S.has_rep a).choose_spec

lemma act_by (a : S.H₀) (z : S.space) :
    (S.action a z).val = S.cls (S.treeRep a) * z.val * (S.cls (S.treeRep a))⁻¹ :=
  (S.act_formula a z _ (S.picked a).1 (S.picked a).2).trans
    ((S.tree_spec a).1.2 ⟨z.val,S.space_D z.property⟩).symm

lemma norm_at {x : Node d} {a : S.H₀} (u : a.val x = x) (t : ℕ) :
    S.cls (S.treeRep a) ∈ normalizer (S.W x t : Set S.Q) :=
  S.normal_W (S.tree_spec a).1 (by rwa [(S.picked a).2]) t

def rankAt {x : Node d} {a : S.H₀} (u : a.val x = x) (t : ℕ) : ℕ :=
  (S.elementary x t).movementRank (S.norm_at u t)

/-- The action used to calculate the rank agrees with the descended action. -/
theorem rank_action {x : Node d} {a : S.H₀} (u : a.val x = x) (t : ℕ) (z : S.W x t) :
    ((S.W x t).normalizerMonoidHom ⟨_,S.norm_at u t⟩ z).val =
      (S.action a ⟨z.val,S.W_space x t z.property⟩).val :=
  (S.act_by a ⟨z.val,S.W_space x t z.property⟩).symm

theorem local_movement {x y : Node d} (a : S.H₀)
    (e : (tree d).Adj x y) (u : a.val x = x) (v : a.val y = y)
    (l : ∃ w, (tree d).Adj x w ∧ a.val w ≠ w) (t : ℕ) :
    t ≤ S.rankAt u t * (rate (cap d)) :=
  S.limit_rank (S.tree_spec a).1 (S.tree_spec a).2 e
    (by rwa [(S.picked a).2]) (by rwa [(S.picked a).2]) (by rwa [(S.picked a).2]) t

theorem deep_movement {x : Node d} (a : S.H₀) (u : a.val x = x) (s : ℕ) (pos : 1 ≤ s)
    (fix : ∀ y ∈ disk x s, a.val y = y)
    (mv : ∃ z ∈ disk x (s+1), a.val z ≠ z) (ht : s ≤ t) :
    t-s ≤ S.rankAt u t * (rate (cap d)) :=
  S.deep_rank (S.tree_spec a).1 (S.tree_spec a).2 (by rwa [(S.picked a).2]) s pos
    (by rwa [(S.picked a).2]) (by rwa [(S.picked a).2]) ht

def pairedNhd (x : Node d) (t : ℕ) :=
  {a : S.HH | (∀ y ∈ disk x t, a.val.1 y = y) ∧
    ∀ z : S.D, z.val ∈ S.F x t → a.val.2 z = z}

theorem paired_base (x : Node d) (U : Set S.HH) :
    U ∈ 𝓝 (1 : S.HH) ↔ ∃ t, S.pairedNhd x t ⊆ U := by
  constructor
  · intro h
    by_contra! no
    have ex (i : ℕ) : ∃ a : S.HH, a ∈ S.pairedNhd x i ∧ a ∉ U :=
      Set.not_subset.mp (no i)
    choose a b e using ex
    have t : Tendsto a atTop (𝓝 1) := by
      apply IsEmbedding.subtypeVal.toIsInducing.tendsto_nhds_iff.mpr
      have l : Tendsto (fun n => (a n).val.1) atTop (𝓝 1) :=
        point_conv.mpr fun y => (eventually_ge_atTop ((tree d).dist x y)).mono
          fun i m => (b i).1 y m
      have r : Tendsto (fun n => (a n).val.2) atTop (𝓝 1) := by
        apply point_conv.mpr
        intro z
        obtain ⟨i,m⟩ := (S.at_F x).mp z.property
        exact (eventually_ge_atTop i).mono (fun j k => (b j).2 _ (S.fm x k m))
      exact l.prodMk_nhds r
    obtain ⟨i,m⟩ := (t.eventually h).exists
    exact e i m
  rintro ⟨t,h⟩
  apply mem_of_superset _ h
  have fin : {z : S.D | z.val ∈ S.F x t}.Finite :=
    Set.Finite.preimage (f := fun b : S.D => b.val) Subtype.val_injective.injOn
      (Set.finite_coe_iff.mpr (inferInstance : Finite (S.F x t)))
  apply Eventually.and
  · exact (eventually_all_finite (S.disk_fin _ _)).mpr fun y _ =>
      point_conv.mp ((continuous_fst.comp continuous_subtypeVal).tendsto (1 : S.HH)) y
  exact (eventually_all_finite fin).mpr fun z _ =>
    point_conv.mp ((continuous_snd.comp continuous_subtypeVal).tendsto (1 : S.HH)) z

end Series
end
end GS
