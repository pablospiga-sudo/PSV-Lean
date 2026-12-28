module

public import PSV.Cosets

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

abbrev smallH := S.H₀.subgroupOf S.H
abbrev K (x : Node d) := stabilizer S.H x
abbrev B (x : Node d) (i : ℕ) := ballKernel (tree d) S.smallH x i

instance small_normal : S.smallH.Normal :=
  ⟨fun _ m g => (mem_normalizer_iff.mp (S.view_normal.2 g.property) _).mp m⟩

lemma Kopen (x : Node d) : CO (S.K x) := (S.compact_open_vertex x).2.2

lemma Bopen (x : Node d) (i : ℕ) : CO (S.B x i) := by
  have e : (S.B x i : Set S.H) = S.neighbourhood x i := by
    ext a
    exact in_ball
  have o : IsOpen (S.B x i : Set S.H) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (by rw [e];exact (S.neighbourhood_base _ _).mpr ⟨_,Set.Subset.rfl⟩)
  exact ⟨(S.Kopen x).1.of_isClosed_subset ((S.B x i).isClosed_of_isOpen o) ball_stab,o⟩

lemma Bbase (x : Node d) {p : S.H → Prop} (h : ∀ᶠ g in 𝓝 1, p g) :
    ∃ i, ∀ g ∈ S.B x i, p g := by
  obtain ⟨i,m⟩ := (S.neighbourhood_base x {g | p g}).mp h
  exact ⟨i,fun _ u => m (in_ball.mp u)⟩

lemma Bone (x : Node d) : S.B x 1 = S.ballOne x :=
  Subgroup.ext fun _ => in_ball

lemma Bmove (g : S.H) (x : Node d) (t : ℕ) : cj g (S.B x t) = S.B (g • x) t := by
  apply le_antisymm
  · rintro _ ⟨a,ma,rfl⟩
    have e : a ∈ S.B (g⁻¹ • (g • x)) t := by rwa [inv_smul_smul]
    change g*a*g⁻¹ ∈ ballKernel (tree d) S.smallH (g • x) t
    simpa only [inv_inv] using pull_ball S.H_act t g⁻¹ a e
  · exact fun a ma => cj_iff.mpr (pull_ball S.H_act t g a ma)

lemma Bnorm (x : Node d) (t : ℕ) : Inside (S.K x) (S.B x t) :=
  ⟨ball_stab, fun _ m => norm_iff.mpr (by rw [S.Bmove,mem_stabilizer_iff.mp m])⟩

lemma Bshift (e : (tree d).Adj x y) : S.B x (t+1) ≤ S.B y t := by
  intro g hg
  refine in_ball.mpr ⟨hg.1,fun v hv => (in_ball.mp hg).2 v ?_⟩
  have h : (tree d).dist x v ≤ (tree d).dist x y + (tree d).dist y v :=
    (regular_tree d).connected.dist_triangle
  rw [dist_eq_one_iff_adj.mpr e] at h
  omega

lemma everywhere (x y : Node d) : ∃ g : S.H, g • x = y :=
  by let _ := S.H_trans; exact exists_smul_eq S.H x y

lemma Hstar (x : Node d) : StarTransitiveAt (tree d) (⊤ : Subgroup S.H) x := by
  let o := root d
  have r : StarTransitiveAt (tree d) (⊤ : Subgroup S.H) o := by
    intro a b ha hb
    have h := S.pair.2.2.1
    rw [← S.local_pair.2] at h
    obtain ⟨_,⟨g,_,rfl⟩,eq⟩ := h (S.label ⟨a,ha⟩) (S.label ⟨b,hb⟩)
    rw [starHom_apply] at eq
    exact ⟨g.val,trivial,mem_stabilizer_iff.mp g.property,congrArg Subtype.val (S.label.injective eq)⟩
  obtain ⟨g,rfl⟩ := S.everywhere o x
  exact move_star S.H_act (g := g) trivial r

lemma H_arc (e : (tree d).Adj x y) (f : (tree d).Adj u w) :
    ∃ g : S.H, g • x = u ∧ g • y = w := by
  obtain ⟨g,rfl⟩ := S.everywhere x u
  obtain ⟨a,_,p,q⟩ := S.Hstar _ _ _ ((S.H_act g _ _).mp e) f
  exact ⟨a*g,by rw [mul_smul,p],by rw [mul_smul,q]⟩

def ActiveAt (a : S.H) (x : Node d) :=
  a ∈ S.smallH ∧ a • x = x ∧ (∃ u, (tree d).Adj x u ∧ a • u = u) ∧
  ∃ w, (tree d).Adj x w ∧ a • w ≠ w

lemma active_move {a : S.H} (h : S.ActiveAt a x) (g : S.H) :
    S.ActiveAt (g*a*g⁻¹) (g • x) := by
  obtain ⟨m,e,⟨u,f,p⟩,w,k,q⟩ := h
  refine ⟨S.small_normal.conj_mem a m g,by rw [mul_smul,inv_smul_smul,mul_smul,e],
    ⟨g • u,(S.H_act g _ _).mp f,by rw [mul_smul,inv_smul_smul,mul_smul,p]⟩,
    g • w,(S.H_act g _ _).mp k,?_⟩
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.injective g).ne q

lemma star_force {a : S.H} (h : S.ActiveAt a x) (N : Subgroup S.H)
    (all : ∀ g : S.H, g • x = y → g*a*g⁻¹ ∈ N) : StarTransitiveAt (tree d) N y := by
  obtain ⟨g,hg⟩ := S.everywhere x (root d)
  have f := S.active_move h g
  rw [hg] at f
  obtain ⟨m,e,⟨u,p,r⟩,w,q,s⟩ := f
  let k : stabilizer S.H (root d) := ⟨_,mem_stabilizer_iff.mpr e⟩
  have rel := S.pair
  rw [← S.local_pair.1,← S.local_pair.2] at rel
  have mem : starHom S.H_act (root d) S.label k ∈
      (S.smallH.subgroupOf (S.K (root d))).map (starHom S.H_act (root d) S.label) := ⟨k,m,rfl⟩
  have fix : starHom S.H_act (root d) S.label k (S.label ⟨u,p⟩) = S.label ⟨u,p⟩ := by
    rw [starHom_apply]; exact congrArg S.label (Subtype.ext r)
  have ne : starHom S.H_act (root d) S.label k ≠ 1 := by
    intro t
    have b := starHom_apply S.H_act _ S.label k ⟨w,q⟩
    rw [t,Equiv.Perm.one_apply] at b
    exact s (congrArg Subtype.val (S.label.injective b.symm))
  obtain ⟨T,_,conj,force⟩ := lift_list S.H_act S.label rel k mem ne fix
  obtain ⟨b,rfl⟩ := S.everywhere (root d) y
  have inc : (T : Set S.H) ⊆ cj b⁻¹ N := by
    intro t ht
    obtain ⟨j,rfl⟩ := conj _ ht
    apply cj_iff.mpr
    have l := all (b*j.val*g) (by rw [mul_smul,hg,mul_smul,mem_stabilizer_iff.mp j.property])
    simpa [k,mul_assoc] using l
  intro u w cu cw
  have back (z : Node d) (hz : (tree d).Adj (b • root d) z) :
      (tree d).Adj (root d) (b⁻¹ • z) :=
    (S.H_act b _ _).mpr (by rwa [smul_inv_smul])
  obtain ⟨j,hj,ej,mj⟩ := force _ inc _ _ (back u cu) (back w cw)
  exact ⟨b*j*b⁻¹,by simpa using (cj_iff.mp hj),by rw [mul_smul,inv_smul_smul,mul_smul,ej],
    by rw [mul_smul,mul_smul,mj,smul_inv_smul]⟩
end Series
end
end PSV

