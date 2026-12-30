module

public import GS.Descent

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

variable {x y : Node d} {g : S.Seq} {a : S.Pair}

lemma fixed_table (g : S.Seq) (B : S.Parts) :
    centralizer ({S.cls g} : Set S.Q) ⊓ S.keep B =
      S.keep (fun i => centralizer ({g i} : Set (S.term i).G) ⊓ B i) := by
  ext z
  rw [mem_inf,mem_centralizer_singleton_iff,Commute,SemiconjBy,← S.rep_eq,
    S.in_keep,S.in_keep]
  have e : (∀ᶠ i in along, S.rep (z*S.cls g) i = S.rep (S.cls g*z) i) ↔
      ∀ᶠ i in along, S.rep z i ∈ centralizer ({g i} : Set (S.term i).G) := by
    apply eventually_congr
    filter_upwards [S.rep_mul z (S.cls g),S.rep_mul (S.cls g) z,S.rep_mk g] with i u v w
    rw [u,v,w,mem_centralizer_singleton_iff]
    rfl
  rw [e,← eventually_and]
  rfl

theorem class_table (g : S.Seq) (B : S.Parts) [Finite (S.keep B)] :
    ∀ᶠ i in along, cl (B i) (g i) = cl (S.keep B) (S.cls g) := by
  let C : S.Parts := fun i => centralizer ({g i} : Set (S.term i).G) ⊓ B i
  have e := S.fixed_table g B
  let _ := finSub (S.keep_le (B := C) (C := B) (Eventually.of_forall fun _ => inf_le_right))
  filter_upwards [S.table B,S.table C] with i t u
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(S.keep C)))
  unfold cl
  conv_lhs => rw [u, show C i = _ from rfl,relIndex_mul_card]
  rw [← e,relIndex_mul_card,t]

lemma normal_W (r : S.Realizes g a) (u : a.1 x = x) (t : ℕ) :
    S.cls g ∈ normalizer (S.W x t : Set S.Q) := by
  have v := r.1 x
  rw [u] at v
  apply mem_normalizer_iff.mpr
  intro b
  exact ⟨S.act_W v,fun h => by simpa [mul_assoc] using S.act_W (S.mv_inv v) h⟩

lemma movement_power (r : S.Realizes g a) (m : ∀ᶠ i in along, g i ∈ S.small i)
    (e : (tree d).Adj x y) (u : a.1 x = x) (v : a.1 y = y)
    (l : ∃ w, (tree d).Adj x w ∧ a.1 w ≠ w) (t : ℕ) :
    c.2.2.val^t ≤ (cl (S.W x t) (S.cls g))^(rate (cap d)) := by
  obtain ⟨w,f,b⟩ := l
  let _ := Fact.mk S.prime
  let _ : Finite (S.keep (S.level x t)) := S.w_fin x t
  obtain ⟨i,hi,k,mx,my,mw,q⟩ := ((S.far (2*t+3)).and (m.and ((r.1 x).and
    ((r.1 y).and ((r.1 w).and (S.class_table g (S.level x t))))))).exists
  have arc : g i ∈ arcGroup (S.term i).A x y :=
    ⟨k,mem_stabilizer_iff.mpr (mx.trans u),mem_stabilizer_iff.mpr (my.trans v)⟩
  have ne : g i ∉ ballKernel (tree d) (S.term i).A x 1 :=
    fun h => b (mw.symm.trans ((in_ball.mp h).2 w (dist_eq_one_iff_adj.mpr f).le))
  unfold W
  rw [← q]
  exact (S.term i).D.movement S.br (S.term i).L (by omega) (S.term i).P hi e arc ne

theorem limit_rank (r : S.Realizes g a) (m : ∀ᶠ i in along, g i ∈ S.small i)
    (e : (tree d).Adj x y) (u : a.1 x = x) (v : a.1 y = y)
    (l : ∃ w, (tree d).Adj x w ∧ a.1 w ≠ w) (t : ℕ) :
    t ≤ (S.elementary x t).movementRank (S.normal_W r u t) * (rate (cap d)) := by
  let _ := Fact.mk S.prime
  apply (Nat.pow_le_pow_iff_right S.prime.one_lt).mp
  rw [pow_mul,← Elementary.class_power]
  exact S.movement_power r m e u v l t

theorem deep_rank (r : S.Realizes g a) (m : ∀ᶠ i in along, g i ∈ S.small i)
    (u : a.1 x = x) (s : ℕ) (pos : 1 ≤ s) (fix : ∀ y ∈ disk x s, a.1 y = y)
    (mv : ∃ z ∈ disk x (s+1), a.1 z ≠ z) (ht : s ≤ t) :
    t-s ≤ (S.elementary x t).movementRank (S.normal_W r u t) * (rate (cap d)) := by
  let _ := Fact.mk S.prime
  obtain ⟨z,k,nz⟩ := mv
  have l : (tree d).dist x z = s+1 := by
    have ne : ¬ (tree d).dist x z ≤ s := fun b => nz (fix z b)
    change (tree d).dist x z ≤ s+1 at k
    omega
  obtain ⟨v,f,b⟩ := (S.term 0).D.pre (show x ≠ z by intro E; simp [E] at l)
  have D : (tree d).dist x v = s := by omega
  obtain ⟨w,e,j⟩ := (S.term 0).D.pre (show x ≠ v by intro E; simp [E] at D; omega)
  have le : S.W v (t-s) ≤ S.W x t := S.W_le (by omega)
  apply (Nat.pow_le_pow_iff_right S.prime.one_lt).mp
  rw [pow_mul,← Elementary.class_power]
  apply (S.movement_power r m e (fix v D.le)
    (fix w (show (tree d).dist x w ≤ s by omega)) ⟨z,f.symm,nz⟩ (t-s)).trans
  exact Nat.pow_le_pow_left (relIndex_le_of_le_right le ri_ne) _

end Series
end
end GS
