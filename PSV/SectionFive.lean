module

public import PSV.LiftRow

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
namespace Series
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def classKernel := (MulAction.toPermHom S.Bar (LC S.Bar)).ker

lemma kernel_test {g : S.Bar} : g ∈ S.classKernel ↔ ∀ a : LC S.Bar, g • a = a :=
  ⟨fun h a => DFunLike.congr_fun (show MulAction.toPermHom _ (LC S.Bar) g = 1 from h) a,
    fun h => Equiv.Perm.ext h⟩

instance class_normal : S.classKernel.Normal := MonoidHom.normal_ker _

lemma class_closed : IsClosed (S.classKernel : Set S.Bar) := by
  have e : (S.classKernel : Set S.Bar) =
      ⋂ a : LC S.Bar, (stabilizer S.Bar a : Set S.Bar) := by
    ext g
    simp only [SetLike.mem_coe,S.kernel_test,Set.mem_iInter,mem_stabilizer_iff]
  rw [e]
  exact isClosed_iInter fun a => (stabilizer S.Bar a).isClosed_of_isOpen a.open_fix

lemma class_nontrivial : (⊤ : LC S.Bar) ≠ ⊥ := by
  intro e
  have eq : (⊤ : Germ S.Bar) = ⊥ := congrArg (fun z : LC S.Bar => z.val) e
  have th : Thin (⊤ : Subgroup S.Bar) := (Germ.zero (n := open_loc (U := ⊤) isOpen_univ)
    (k := isClosed_univ)).mp eq
  apply S.bar_topology.2.2
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  exact th.mono fun _ h => h trivial

theorem class_kernel_large (U : Subgroup S.Bar) (o : CO U) : U ⊓ S.classKernel ≠ ⊥ := by
  intro e
  have f : LC.FaithOn U := by
    intro g hg k
    have m : g ∈ U ⊓ S.classKernel := ⟨hg,S.kernel_test.mpr k⟩
    rwa [e,Subgroup.mem_bot] at m
  have core : U.normalCore = ⊥ := S.no_compact_normal _
    (o.1.of_isClosed_subset (U.normalCore_isClosed (U.isClosed_of_isOpen o.2)) U.normalCore_le)
  obtain ⟨T,k,m⟩ := S.bar_generates
  obtain ⟨a,g,l⟩ := LC.compression o f S.class_nontrivial core k m
  obtain ⟨D,n,_,i,p,q⟩ := LC.disjoint_row o f l
  exact S.impossible_row g D n i p q

theorem class_kernel_ne : S.classKernel ≠ ⊥ := by
  intro e
  have h := S.class_kernel_large _ (S.proj_CO (S.Bopen (root d) 1))
  exact h (by rw [e,inf_bot_eq])

/-- Every centraliser-lattice class has finite orbit under the whole quotient. -/
theorem orbit_finite (a : LC S.Bar) : (MulAction.orbit S.Bar a).Finite := by
  obtain ⟨T,k,h⟩ := S.bar_cocompact _ S.class_kernel_ne
  have f := finite_values k (fun g => g • a) ((near_open a.open_fix).mono fun _ m b =>
    by rw [mul_smul,mem_stabilizer_iff.mp m])
  apply f.subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨b,r,m⟩ := h g
  have l := S.kernel_test.mp m (g • a)
  rw [mul_smul,inv_smul_smul] at l
  exact ⟨b,r,l⟩

structure LatticeFacts : Prop where
  soluble : ∀ (x : Node d) (A : Subgroup S.H), A ≤ S.B x 1 →
    LocN A → Group.IsSolvable A → A = ⊥
  arc : ∀ {x y : Node d}, (tree d).Adj x y → arcGroup S.smallH x y ⊓ delta S.H = ⊥
  discrete : DiscreteTopology (delta S.H)
  closed : IsClosed (delta S.H : Set S.H)
  finiteVertex : ∀ x, ((delta S.H : Set S.H) ∩ S.K x).Finite
  localTopology : LocallyCompactSpace S.Bar ∧ TotallyDisconnectedSpace S.Bar ∧
    ¬ DiscreteTopology S.Bar
  generated : ∃ T : Set S.Bar, IsCompact T ∧ Subgroup.closure T = ⊤
  noQuasi : delta S.Bar = ⊥
  noncompact : ¬ IsCompact (Set.univ : Set S.Bar)
  cocompact : ∀ (N : Subgroup S.Bar) [N.Normal], N ≠ ⊥ → CompactSpace (S.Bar ⧸ N)
  finiteIndex : ∀ {U A : Subgroup S.Bar} [U.FiniteIndex],
    IsOpen (U : Set S.Bar) → Inside U A → IsCompact (A : Set S.Bar) → A = ⊥
  noAbelian : ∀ {A : Subgroup S.Bar}, LocN A → Ab A → A = ⊥
  kernel : IsClosed (S.classKernel : Set S.Bar) ∧ S.classKernel ≠ ⊥
  orbits : ∀ a : LC S.Bar, (MulAction.orbit S.Bar a).Finite

theorem lattice_facts : S.LatticeFacts :=
  ⟨fun _ _ => S.no_soluble, S.delta_arc,S.delta_disc,S.delta_closed,S.delta_K,
    S.bar_topology,S.bar_generates,S.bar_quiet,S.bar_noncompact,S.compact_quotient,
    S.finite_index_obstruction,S.bar_no_ab,⟨S.class_closed,S.class_kernel_ne⟩,S.orbit_finite⟩

end Series

theorem section_five (bad : ¬ RelativeBound.{u,v}) :
    ∃ d h, 3 ≤ d ∧ 0 < h ∧ ¬ BoundedAt.{u,v} d h ∧
      (∀ j, 0 < j → j < d → ∀ k, 0 < k → BoundedAt.{u,v} j k) ∧
      ∃ (c : PairCode d) (S : Series.{v} d h c), S.Conclusions ∧ S.LatticeFacts ∧
        ∀ (x : Node d) (A : Subgroup S.H) (g : S.H),
          (∀ i : ℕ, cj (g^i) A ≤ S.ballOne x) →
          (∀ i j : ℕ, i ≠ j → cj (g^i) A ≤ centralizer (cj (g^j) A : Set S.H)) →
          Group.IsSolvable A := by
  obtain ⟨d,h,b,k,f,m,c,S,r,n⟩ := section_four bad
  exact ⟨d,h,b,k,f,m,c,S,r,S.lattice_facts,n⟩

end
end PSV

