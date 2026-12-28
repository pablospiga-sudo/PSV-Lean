module

public import PSV.Bar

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

lemma no_finite_reps {R : Set (Node d)} (r : R.Finite)
    (rep : ∀ y, ∃ a : S.H, a ∈ delta S.H ∧ ∃ x ∈ R, a • x = y) : False := by
  choose a ha x hx eq using rep
  let T := ⋃ u ∈ R, (tree d).neighborSet u
  have f : T.Finite := r.biUnion fun u _ => S.star_finite u
  have v : ∀ᶠ g in 𝓝 (1 : S.H), ∀ z ∈ T, Commute (a z) g :=
    (eventually_all_finite f).mpr fun z _ => delta_iff.mp (ha z)
  have w : ∀ᶠ g in 𝓝 (1 : S.H), ∀ z ∈ R, g • z = z :=
    (eventually_all_finite r).mpr fun z _ => near_open (S.Kopen z).2
  obtain ⟨g,_,ne,p,q⟩ := kill_thin S.Hlarge (v.and w)
  let o := x (root d)
  have all (y : Node d) : ∃ b : S.H, Commute b g ∧ ∃ z ∈ R, b • z = y := by
    refine spread (regular_tree d).connected (x := o)
      (P := fun y => ∃ b : S.H, Commute b g ∧ ∃ z ∈ R, b • z = y)
      ⟨1,Commute.one_left _,o,hx _,one_smul _ _⟩ ?_ y
    rintro u w e ⟨b,hb,z,hz,rfl⟩
    have m : b⁻¹ • w ∈ T := Set.mem_iUnion₂.mpr
      ⟨z,hz,(S.H_act b _ _).mpr (by rwa [smul_inv_smul])⟩
    exact ⟨b*a _,hb.mul_left (p _ m),_,hx _,by rw [mul_smul,eq,smul_inv_smul]⟩
  let _ := S.H_faith
  apply ne
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Node d)
  intro z
  obtain ⟨k,hk,y,m,rfl⟩ := all z
  rw [← mul_smul,hk.symm.eq,mul_smul,q _ m,one_smul]

theorem bar_noncompact : ¬ IsCompact (Set.univ : Set S.Bar) := by
  intro c
  let o := root d
  obtain ⟨F,_,hit⟩ := compact_cover c (near_open (S.proj_CO (S.Kopen o)).2)
  choose r hr using S.project_surj
  apply S.no_finite_reps (F.finite_toSet.image fun p => r p • o)
  intro y
  obtain ⟨b,rfl⟩ := S.everywhere o y
  obtain ⟨p,hp,u,mu,e⟩ := hit (S.proj b) trivial
  have k : S.proj (r p*u) = S.proj b := by rw [map_mul,hr,e,mul_inv_cancel_left]
  refine ⟨b*(r p*u)⁻¹,(S.project_ker _).mp (by rw [map_mul,map_inv,k,mul_inv_cancel]),
    _,⟨p,hp,rfl⟩,?_⟩
  have f : (r p*u) • o = r p • o := by rw [mul_smul,mem_stabilizer_iff.mp mu]
  dsimp only
  rw [← f,mul_smul,inv_smul_smul]

lemma transport_compact (x y : Node d) : IsCompact {g : S.H | g • x = y} := by
  obtain ⟨a,rfl⟩ := S.everywhere x y
  have e : {g : S.H | g • x = a • x} = (fun g => a*g) '' (S.K x : Set S.H) := by
    ext g
    constructor
    · intro h
      exact ⟨a⁻¹*g,mem_stabilizer_iff.mpr (by rw [mul_smul,inv_smul_eq_iff]; exact h),
        mul_inv_cancel_left _ _⟩
    · rintro ⟨k,m,rfl⟩
      exact (mul_smul _ _ _).trans (congrArg (fun z => a • z) (mem_stabilizer_iff.mp m))
  rw [e]
  exact (S.Kopen x).1.image (continuous_const.mul continuous_id)

lemma H_generates : ∃ T : Set S.H, IsCompact T ∧ Subgroup.closure T = ⊤ := by
  let o := root d
  refine generate S.H.subtype ⊤ o (S.star_finite o) (fun g _ => S.H_act g) ?_ ?_
  · intro y
    obtain ⟨g,hg⟩ := S.everywhere o y
    exact ⟨g,trivial,hg⟩
  intro y
  convert S.transport_compact o y using 1
  ext g
  exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩

lemma bar_generates : ∃ T : Set S.Bar, IsCompact T ∧ Subgroup.closure T = ⊤ := by
  obtain ⟨T,k,m⟩ := S.H_generates
  refine ⟨S.proj '' T,k.image S.project_cont,top_unique ?_⟩
  rw [← map_top_of_surjective S.proj S.project_surj,← m]
  exact map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr
    fun a ha => Subgroup.subset_closure ⟨a,ha,rfl⟩)

lemma two_orbits (e : (tree d).Adj x y) (N : Subgroup S.H)
    (tr : ∀ z, StarTransitiveAt (tree d) N z) (v : Node d) :
    ∃ b ∈ N, b • v = x ∨ b • v = y := by
  refine spread (regular_tree d).connected (x := x)
    (P := fun v => ∃ b ∈ N, b • v = x ∨ b • v = y)
    ⟨1,one_mem _,Or.inl (one_smul _ _)⟩ ?_ v
  rintro a w f ⟨b,hb,u⟩
  have h := (S.H_act b _ _).mp f
  rcases u with m|m
  · rw [m] at h
    obtain ⟨g,hg,_,r⟩ := tr x _ _ h e
    exact ⟨g*b,mul_mem hg hb,Or.inr (by rw [mul_smul,r])⟩
  · rw [m] at h
    obtain ⟨g,hg,_,r⟩ := tr y _ _ h e.symm
    exact ⟨g*b,mul_mem hg hb,Or.inl (by rw [mul_smul,r])⟩

theorem bar_cocompact (N : Subgroup S.Bar) [N.Normal] (ne : N ≠ ⊥) :
    ∃ T : Set S.Bar, IsCompact T ∧ ∀ g : S.Bar, ∃ a ∈ T, a*g⁻¹ ∈ N := by
  have l : LocN N := Eventually.of_forall fun g => (show (⊤ : Subgroup S.Bar) ≤ normalizer (N : Set S.Bar) from le_normalizer_of_normal) (show g ∈ ⊤ from trivial)
  let J := N.comap S.proj
  let U := S.B (root d) 1
  have n : U ⊓ J ≠ ⊥ := by
    obtain ⟨_,m,k,g,h,rfl⟩ := kill_thin (S.bar_large l ne)
      (near_open (S.proj_CO (S.Bopen (root d) 1)).2)
    intro e
    have a : g ∈ U ⊓ J := ⟨h,m⟩
    rw [e,Subgroup.mem_bot] at a
    exact k (by rw [a,map_one])
  obtain ⟨_,_,_,a,ma,x,_,p⟩ := S.deep_active (show U ⊓ J ≤ S.B (root d) 1 from inf_le_left) n
  obtain ⟨y,e,_⟩ := p.2.2.1
  have tr (z : Node d) := S.star_force p (y := z) J
    (fun g _ => (inferInstance : J.Normal).conj_mem a ma.2 g)
  refine ⟨_,((S.transport_compact x x).union (S.transport_compact x y)).image S.project_cont,?_⟩
  intro g
  obtain ⟨b,rfl⟩ := S.project_surj g
  obtain ⟨u,hu,v⟩ := S.two_orbits e J tr (b • x)
  exact ⟨S.proj (u*b),⟨u*b,by rw [← mul_smul] at v;exact v,rfl⟩,
    by rw [map_mul,mul_inv_cancel_right];exact hu⟩
end Series
end
end PSV

