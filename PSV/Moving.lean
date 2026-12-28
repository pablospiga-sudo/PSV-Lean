module

public import PSV.TreeLocal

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

lemma deep_active {A : Subgroup S.H} (l : A ≤ S.B x 1) (n : A ≠ ⊥) :
    ∃ t, 1 ≤ t ∧ A ≤ S.B x t ∧ ∃ a ∈ A, ∃ y, (tree d).dist x y = t ∧ S.ActiveAt a y := by
  classical
  have ex : ∃ t, ¬ A ≤ S.B x (t+1) := by
    by_contra! h
    apply n
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g m
    exact Subtype.ext (Equiv.Perm.ext (fun y =>
      (in_ball.mp (h ((tree d).dist x y) m)).2 y (Nat.le_succ _)))
  let t := Nat.find ex
  have no : ¬ A ≤ S.B x (t+1) := Nat.find_spec ex
  have p : 1 ≤ t := by by_contra! k; rw [show t = 0 by omega] at no;exact no l
  have le : A ≤ S.B x t := by
    have y := not_not.mp (Nat.find_min ex (show t-1 < t by omega))
    rwa [Nat.sub_add_cancel p] at y
  obtain ⟨a,m,k⟩ := ng_exists no
  obtain ⟨z,dz,nz⟩ := Depth.moved (show Depth (tree d) S.smallH x t a from ⟨le m,k⟩)
  obtain ⟨y,e,b⟩ := (S.term 0).D.pre (show x ≠ z by intro he; simp [he] at dz)
  have f : (tree d).dist x y = t := by omega
  obtain ⟨w,r,s⟩ := (S.term 0).D.pre (show x ≠ y by intro he; simp [he] at f; omega)
  exact ⟨t,p,le,a,m,y,f,(le m).1,(in_ball.mp (le m)).2 _ f.le,
    ⟨w,r,(in_ball.mp (le m)).2 _ (by omega)⟩,z,e.symm,nz⟩

lemma small_star {L N : Subgroup S.H} (m : N ≤ QC L) (tr : StarTransitiveAt (tree d) N x) :
    ∀ᶠ g in 𝓝 (1 : S.H), g ∈ L → StarTransitiveAt (tree d) (centralizer ({g} : Set S.H)) x := by
  have e : ∀ᶠ g in 𝓝 (1 : S.H), ∀ u ∈ (tree d).neighborSet x, ∀ w ∈ (tree d).neighborSet x,
      g ∈ L → ∃ a ∈ centralizer ({g} : Set S.H), a • x = x ∧ a • u = w := by
    refine (eventually_all_finite (S.star_finite x)).mpr fun u hu =>
      (eventually_all_finite (S.star_finite x)).mpr fun w hw => ?_
    obtain ⟨a,ma,b,c⟩ := tr u w hu hw
    exact (qc_iff.mp (m ma)).mono fun _ h k => ⟨a,mem_centralizer_singleton_iff.mpr (h k),b,c⟩
  exact e.mono fun _ h k u w hu hw => h u hu w hw k

lemma quiet_stop {L : Subgroup S.H} (large : ¬ Thin L)
    (inv : ∀ g : S.H, NearEq (cj g L) L)
    {a : S.H} (m : a ∈ QC L) (act : S.ActiveAt a x) : False := by
  have tr (z : Node d) : StarTransitiveAt (tree d) (QC L) z := by
    apply S.star_force act
    intro g _
    have h := cj_in g m
    rwa [qc_conj,qc_same (inv g)] at h
  obtain ⟨y,e,_⟩ := act.2.2.1
  obtain ⟨g,hg,ne,f,p,q⟩ := kill_thin large ((near_open (S.Bopen x 1).2).and
    ((S.small_star le_rfl (tr x)).and (S.small_star le_rfl (tr y))))
  have n : centralizer ({g} : Set S.H) ≤ normalizer (zpowers g : Set S.H) := by
    intro u hu
    apply centralizer_le_normalizer
    apply mem_centralizer_iff.mpr
    intro b hb
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hb
    exact ((mem_centralizer_singleton_iff.mp hu).zpow_right i).symm
  have move (v : Node d) (r : StarTransitiveAt (tree d) (centralizer ({g} : Set S.H)) v) :
      StarTransitiveAt (tree d) (normalizer (zpowers g : Set S.H)) v := by
    intro b c hb hc
    obtain ⟨k,mk,t⟩ := r b c hb hc
    exact ⟨k,n mk,t⟩
  let _ := S.H_faith
  exact ne (zpowers_eq_bot.mp (propagation (regular_tree d).connected S.H_act e _
    (zpowers_le.mpr (ball_arc e f).2) (move x (p hg)) (move y (q hg))))

lemma quiet_ball (x : Node d) {L : Subgroup S.H} (large : ¬ Thin L)
    (inv : ∀ g : S.H, NearEq (cj g L) L) : S.B x 1 ⊓ QC L = ⊥ := by
  by_contra n
  obtain ⟨_,_,_,a,m,_,_,e⟩ := S.deep_active (x := x)
    (show S.B x 1 ⊓ QC L ≤ S.B x 1 from inf_le_left) n
  exact S.quiet_stop large inv m.2 e

lemma Hlarge : ¬ Thin (⊤ : Subgroup S.H) := by
  intro t
  apply S.nondiscrete
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  exact t.mono fun _ h => h trivial

lemma delta_B (x : Node d) : S.B x 1 ⊓ delta S.H = ⊥ :=
  S.quiet_ball x S.Hlarge fun g => by
    rw [cj_id (show g ∈ normalizer ((⊤ : Subgroup S.H) : Set S.H) from le_normalizer trivial)]
    exact Eventually.of_forall fun _ => Iff.rfl

lemma delta_arc (e : (tree d).Adj x y) :
    arcGroup S.smallH x y ⊓ delta S.H = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a m
  have ax := mem_stabilizer_iff.mp m.1.2.1
  by_cases k : a ∈ S.B x 1
  · have h : a ∈ S.B x 1 ⊓ delta S.H := ⟨k,m.2⟩
    rwa [S.delta_B,Subgroup.mem_bot] at h
  exfalso
  refine S.quiet_stop S.Hlarge (fun g => ?_) m.2
    (x := x) ⟨m.1.1,ax,⟨y,e,mem_stabilizer_iff.mp m.1.2.2⟩,?_⟩
  · rw [cj_id (show g ∈ normalizer ((⊤ : Subgroup S.H) : Set S.H) from le_normalizer trivial)]
    exact Eventually.of_forall fun _ => Iff.rfl
  by_contra! h
  apply k
  refine in_ball.mpr ⟨m.1.1,fun v hv => ?_⟩
  by_cases z : (tree d).dist x v = 0
  · rwa [← (regular_tree d).connected.dist_eq_zero_iff.mp z]
  exact h v (dist_eq_one_iff_adj.mp (by omega))
end Series
end
end PSV

