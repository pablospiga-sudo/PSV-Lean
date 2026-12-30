module

public import GS.Stable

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

variable {x y : Node d} {g k : S.Seq} {a b : S.Pair}

lemma seq_space (m : S.Realizes g a) : S.cls g ∈ normalizer (S.space : Set S.Q) := by
  apply mem_normalizer_iff.mpr
  intro z
  have move {g : S.Seq} {a : S.Pair} (e : S.Realizes g a) {z : S.Q} (h : z ∈ S.space) :
      S.cls g * z * (S.cls g)⁻¹ ∈ S.space := by
    obtain ⟨i,u⟩ := h
    exact S.W_space _ i (S.act_W (e.1 _) u)
  exact ⟨move m,fun t => by simpa [mul_assoc] using move (S.realize_inv m) t⟩

lemma fixes_W (x : Node d) (t : ℕ) {z : S.Q} (u : z ∈ S.W x t)
    (m : ∀ᶠ i in along, g i ∈ (S.term i).A)
    (v : ∀ y ∈ disk x (t+3), S.Moves g y y) : S.cls g * z * (S.cls g)⁻¹ = z := by
  apply S.rep_eq.mp
  filter_upwards [S.in_keep.mp u,m,(eventually_all_finite (S.disk_fin _ _)).mpr v,
    S.conj_rep g z] with i h b e r
  have c : Layer (tree d) (S.term i).A c.2.2.val (S.term i).r x t ≤
      centralizer (ballKernel (tree d) (S.term i).A x (t+3) : Set (S.term i).G) := by
    apply (S.term i).D.layer_le_iff.mpr
    intro w k
    exact (S.term i).D.block_cent.trans (centralizer_le ((S.term i).D.ball_le (by omega)))
  rw [r,mul_inv_eq_iff_eq_mul]
  exact mem_centralizer_iff.mp (c h) _ (in_ball.mpr ⟨b,e⟩)

theorem descend (x : Node d) (t : ℕ) (z : S.D) (u : z.val ∈ S.W x t)
    (ma : a ∈ S.AA) (mb : b ∈ S.AA) (e : ∀ y ∈ disk x (t+3), a.1 y = b.1 y) :
    a.2 z = b.2 z := by
  obtain ⟨g,r,m⟩ := S.AA.mul_mem (S.AA.inv_mem mb) ma
  have f := S.fixes_W (g := g) x t u m (fun y hy => by
    have q := r.1 y
    change S.Moves g y (b.1.symm (a.1 y)) at q
    rwa [e _ hy,Equiv.symm_apply_apply] at q)
  have w := Subtype.ext ((r.2 z).symm.trans f)
  exact (b.2.symm_apply_eq.mp (show b.2.symm (a.2 z) = z from w))

theorem same_W (z : S.D) (u : z.val ∈ S.space) (ma : a ∈ S.AA) (mb : b ∈ S.AA)
    (e : a.1 = b.1) : a.2 z = b.2 z := by
  obtain ⟨i,k⟩ := u
  exact S.descend _ i z k ma mb (fun _ _ => by rw [e])

lemma lifts_H₀ (a : S.H₀) :
    ∃ b ∈ S.AA, b.1 = a.val := a.property

def pick (a : S.H₀) : S.Pair := (S.lifts_H₀ a).choose

lemma picked (a : S.H₀) : S.pick a ∈ S.AA ∧ (S.pick a).1 = a.val :=
  (S.lifts_H₀ a).choose_spec

def spaceAct (a : S.H₀) : MulAut S.space :=
  S.space.normalizerMonoidHom
    ⟨S.cls ((show ∃ g, S.Realizes g (S.pick a) ∧ ∀ᶠ i in along, g i ∈ S.small i
      from (S.picked a).1).choose),S.seq_space (a := S.pick a) (Exists.choose_spec
        (show ∃ g, S.Realizes g (S.pick a) ∧ ∀ᶠ i in along, g i ∈ S.small i
          from (S.picked a).1)).1⟩

lemma act_formula (f : S.H₀) (z : S.space) (b : S.Pair) (mb : b ∈ S.AA) (e : b.1 = f.val) :
    (S.spaceAct f z).val = (b.2 ⟨z.val,S.space_D z.property⟩).val := by
  have m : ∃ g, S.Realizes g (S.pick f) ∧ ∀ᶠ i in along, g i ∈ S.small i := (S.picked f).1
  exact (m.choose_spec.1.2 ⟨z.val,S.space_D z.property⟩).trans
    (congrArg Subtype.val (S.same_W _ z.property (S.picked f).1 mb ((S.picked f).2.trans e.symm)))

def action : S.H₀ →* MulAut S.space where
  toFun := S.spaceAct
  map_one' := by
    apply MulEquiv.ext
    intro z
    exact Subtype.ext (S.act_formula 1 z 1 (one_mem _) rfl)
  map_mul' a b := by
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    change _ = (S.spaceAct a (S.spaceAct b z)).val
    rw [S.act_formula (a*b) z (S.pick a*S.pick b) (mul_mem (S.picked a).1 (S.picked b).1)
      (by change (S.pick a).1 * (S.pick b).1 = _; rw [(S.picked a).2,(S.picked b).2]; rfl),
      S.act_formula a _ _ (S.picked a).1 (S.picked a).2]
    exact congrArg (fun w : S.D => ((S.pick a).2 w).val)
      (Subtype.ext (S.act_formula b z _ (S.picked b).1 (S.picked b).2).symm)

end Series
end
end GS
