module

public import GS.Retained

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

variable {x y z : Node d} {g k : S.Seq}

def disk (x : Node d) (t : ℕ) := {y | (tree d).dist x y ≤ t}

include S in
lemma disk_fin (x : Node d) (t : ℕ) : (disk x t).Finite := by
  induction t with
  | zero =>
    have e : disk x 0 = {x} := by
      ext z
      simp [disk,(biregular_tree d).connected.dist_eq_zero_iff,eq_comm]
    rw [e]; exact Set.finite_singleton _
  | succ t ih =>
    have b : ∀ v, ((tree d).neighborSet v).Finite := by
      intro v
      obtain ⟨_,_,⟨l⟩⟩ := (S.term 0).D.label v
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ l.symm)
    apply (ih.union (ih.biUnion (fun v _ => b v))).subset
    intro z hz
    by_cases e : x = z
    · exact .inl (by simp [e,disk])
    obtain ⟨v,a,m⟩ := (S.term 0).D.pre e
    change (tree d).dist x z ≤ t+1 at hz
    exact .inr (Set.mem_biUnion (show v ∈ disk x t from by unfold disk; simp; omega) a.symm)

def Moves (g : S.Seq) (x y : Node d) := ∀ᶠ i in along, g i • x = y

lemma mv_inv (a : S.Moves g x y) : S.Moves g⁻¹ y x :=
  Eventually.mono a fun _ t => inv_smul_eq_iff.mpr t.symm

lemma mv_mul (a : S.Moves g y z) (b : S.Moves k x y) : S.Moves (g*k) x z :=
  (Eventually.and a b).mono fun i t => show (g i*k i) • x = z by rw [mul_smul,t.2,t.1]

lemma mv_one (x : Node d) : S.Moves 1 x x := Eventually.of_forall fun _ => one_smul _ _

lemma mv_only (a : S.Moves g x y) (b : S.Moves g x z) : y = z := by
  obtain ⟨_,u,v⟩ := (Eventually.and a b).exists
  exact u.symm.trans v

lemma mv_all (a : S.Moves g x y) (z : Node d) : ∃ w, S.Moves g z w := by
  have b : ∀ᶠ i in along, ∃ w ∈ disk y ((tree d).dist x z), g i • z = w := by
    refine Eventually.mono a fun i t => ⟨g i • z,?_,rfl⟩
    change (tree d).dist y (g i • z) ≤ _
    rw [← t,(S.term i).D.dist]
  obtain ⟨w,_,v⟩ := (Ultrafilter.eventually_exists_mem_iff (S.disk_fin _ _)).mp b
  exact ⟨w,v⟩

abbrev Pair := Equiv.Perm (Node d) × Equiv.Perm S.D

def Realizes (g : S.Seq) (f : S.Pair) :=
  (∀ x, S.Moves g x (f.1 x)) ∧ ∀ a : S.D, S.cls g * a.val * (S.cls g)⁻¹ = (f.2 a).val

lemma conj_rep (g : S.Seq) (a : S.Q) :
    ∀ᶠ i in along, S.rep (S.cls g * a * (S.cls g)⁻¹) i = g i * S.rep a i * (g i)⁻¹ := by
  apply (S.same (b := g*S.rep a*g⁻¹)).mp
  rw [repr,map_mul,map_mul,repr,map_inv]

lemma act_F (a : S.Moves g x y) {b : S.Q} (m : b ∈ S.F x t) :
    S.cls g * b * (S.cls g)⁻¹ ∈ S.F y t := by
  apply S.in_keep.mpr
  filter_upwards [show ∀ᶠ i in along, g i • x = y from a,S.in_keep.mp m,S.conj_rep g b]
    with i u v w
  rw [w,← u]
  exact ((S.term i).D.ball_conj _ _ _ _).mpr v

lemma act_W (a : S.Moves g x y) {b : S.Q} (m : b ∈ S.W x t) :
    S.cls g * b * (S.cls g)⁻¹ ∈ S.W y t := by
  apply S.in_keep.mpr
  filter_upwards [show ∀ᶠ i in along, g i • x = y from a,S.in_keep.mp m,S.conj_rep g b]
    with i u v w
  rw [w,← u]
  exact (S.term i).D.layer_push (g i) _ _ _ _ (mem_map.mpr ⟨_,v,rfl⟩)

lemma norm_D (a : S.Moves g x y) : S.cls g ∈ normalizer (S.D : Set S.Q) := by
  have push {k : S.Seq} {x y : Node d} (e : S.Moves k x y) : cj (S.cls k) S.D ≤ S.D := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨t,m⟩ := (S.at_F x).mp hb
    exact S.F_D y t (S.act_F e m)
  exact norm_of_cj (push a) (by rw [← map_inv]; exact push (S.mv_inv a))

theorem realize (a : S.Moves g x y) : ∃ f, S.Realizes g f := by
  choose p hp using S.mv_all a
  choose q hq using S.mv_all (S.mv_inv a)
  have l (u : Node d) : q (p u) = u :=
    S.mv_only (hq _) (S.mv_inv (hp u))
  have r (u : Node d) : p (q u) = u :=
    S.mv_only (hp _) (by simpa only [inv_inv] using S.mv_inv (hq u))
  let s := S.D.normalizerMonoidHom ⟨S.cls g,S.norm_D a⟩
  exact ⟨(⟨p,q,l,r⟩,s.toEquiv),hp,fun _ => rfl⟩

variable {f b : S.Pair}

lemma realize_mul (a : S.Realizes g f) (s : S.Realizes k b) : S.Realizes (g*k) (f*b) := by
  refine ⟨fun x => S.mv_mul (a.1 _) (s.1 x),fun z => ?_⟩
  change _ = (f.2 (b.2 z)).val
  rw [map_mul,mul_inv_rev,← a.2,← s.2]
  simp only [mul_assoc]

lemma realize_inv (a : S.Realizes g f) : S.Realizes g⁻¹ f⁻¹ := by
  constructor
  · intro x
    change S.Moves g⁻¹ x (f.1.symm x)
    simpa only [Equiv.apply_symm_apply] using S.mv_inv (a.1 (f.1.symm x))
  intro z
  have t := a.2 (f.2.symm z)
  rw [Equiv.apply_symm_apply] at t
  rw [map_inv,← t,inv_inv]
  simp only [mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one]
  rfl

lemma realize_one : S.Realizes 1 1 :=
  ⟨S.mv_one,fun z => by rw [map_one,one_mul,inv_one,mul_one];rfl⟩

lemma realize_eq (a : S.Realizes g f) (e : ∀ᶠ i in along, g i = k i) : S.Realizes k f := by
  refine ⟨fun x => (e.and (a.1 x)).mono fun _ t => t.1 ▸ t.2,fun z => ?_⟩
  rw [← S.same.mpr e,a.2]


end Series
end
end GS
