module

public import GS.FixedGrowth

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

lemma many_powers (b n : ℕ) : (b+n)*b^n ≤ b*(b+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ b,pow_succ (b+1),← mul_assoc b]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [← Nat.add_assoc]
    calc
      _ = ((b+n+1)*b)*b^n := by ring
      _ ≤ ((b+n)*(b+1))*b^n := Nat.mul_le_mul_right _ (by
        rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_one];omega)
      _ = _ := by ring

lemma orbit_power {m C s k : ℕ} (hm : 0 < m)
    (w : m^(C*C+1) ≤ k^(C*C+1) * 2^(C*(C*(1+Nat.log 2 m)+s))) :
    m ≤ k^(C*C+1) * 2^(C*(C+s)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm : 0 < m^(C*C))
  rw [← pow_succ']
  apply w.trans
  rw [show C*(C*(1+Nat.log 2 m)+s) = C*(C+s)+Nat.log 2 m*(C*C) by ring,
    pow_add 2,pow_mul 2 (Nat.log 2 m),← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hm.ne') _)

namespace Series
variable {d : Degrees} {h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {A : Subgroup S.HH}
theorem fixed_slow (no : S.Incompatible) (p : S.Substantial A) (k : ℕ) :
    ∃ s, ∀ t, S.countFixed A t ^ k ≤ 2^(constant (cap d) h * (t+s)) := by
  have b := S.prime.two_le
  have e := c.2.2.isLt
  have q : 0 < cost (cap d) := by unfold cost; exact Nat.mul_pos (by omega) (by omega)
  let n := cost (cap d)*k
  have l : k*(cost (cap d))^n ≤ (cost (cap d)+1)^n := by
    apply Nat.le_of_mul_le_mul_left _ q
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (many_powers _ n)
  obtain ⟨s,w⟩ := S.fixed_iterate no n p
  refine ⟨s,fun t => (Nat.pow_le_pow_iff_left (Nat.pow_pos q (n := n)).ne').mp ?_⟩
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (show S.countFixed A t > 0 from Nat.card_pos) l).trans (w t)

abbrev upstairsK (x : Node d) := (S.K x).comap S.rho
lemma upstairs_open (x : Node d) : CO (S.upstairsK x) :=
  ⟨(S.compact_open_vertex x).1,(S.compact_open_vertex x).2.1⟩

theorem fixed_orbit_estimate (p : S.Substantial A) :
    ∃ k : ℕ, ∀ z ∈ S.invariants A, (S.orb (root d) z).ncard ≤
      k*S.countFixed A (constant (cap d) h * (1+Nat.log 2 (S.orb (root d) z).ncard)) := by
  let x := root d
  obtain ⟨T,mt,cover⟩ := compact_cover (S.upstairs_open x).1 p.localN
  refine ⟨Nat.card T,fun z hz => ?_⟩
  let m := (S.orb x z).ncard
  let t := constant (cap d) h * (1+Nat.log 2 m)
  have a : 1 ≤ m := (Set.ncard_pos (S.orb_fin x z)).mpr ⟨z,1,one_mem _,rfl,rfl⟩
  have r := S.small_orbits x z a le_rfl
  let f (b : T × S.sliceFixed A t) := S.rot b.1.val b.2.val
  have j : S.orb x z ⊆ Set.range f := by
    rintro _ ⟨g,b,u,rfl⟩
    let s : S.HH := ⟨g,b⟩
    have ms : s ∈ S.upstairsK x := u
    obtain ⟨c,m,h⟩ := cover s ms
    have w : c⁻¹*s ∈ S.upstairsK x := (S.upstairsK x).mul_mem (inv_mem (mt _ m)) ms
    have fixed : S.rot (c⁻¹*s) z ∈ S.sliceFixed A t := by
      apply S.slice_mem.mpr
      refine ⟨S.rotate_fixed _ hz (cj_id h).ge,?_⟩
      have j := (S.act_named (c⁻¹*s).property x t z).1.mp r
      rw [show (c⁻¹*s).val.1 x = x from w] at j
      exact j
    exact ⟨(⟨c,m⟩,⟨_,fixed⟩),show S.rot c (S.rot (c⁻¹*s) z) = S.rot s z by
      rw [← S.rot_mul,mul_inv_cancel_left]⟩
  have l := Set.ncard_le_ncard j (Set.finite_range f)
  have v := Nat.card_le_card_of_surjective (Set.rangeFactorization f) (Set.rangeFactorization_surjective (f := f))
  rw [Nat.card_coe_set_eq,Nat.card_prod] at v
  exact l.trans v

theorem fixed_finite (no : S.Incompatible) (p : S.Substantial A) : Finite (S.invariants A) := by
  let C := constant (cap d) h
  obtain ⟨k,w⟩ := S.fixed_orbit_estimate p
  obtain ⟨s,v⟩ := S.fixed_slow no p (C*C+1)
  let M := k^(C*C+1)*2^(C*(C+s))
  have l (z : S.invariants A) : z.val.val ∈ S.F (root d) (C*(1+Nat.log 2 M)) := by
    have j : 0 < (S.orb (root d) z.val).ncard :=
      (Set.ncard_pos (S.orb_fin _ _)).mpr ⟨z.val,1,one_mem _,rfl,rfl⟩
    have h := Nat.pow_le_pow_left (w z.val z.property) (C*C+1)
    rw [mul_pow] at h
    have b : (S.orb (root d) z.val).ncard ≤ M :=
      orbit_power j (h.trans (Nat.mul_le_mul_left _ (v _)))
    exact S.small_orbits _ _ (j.trans_le b) b
  exact Finite.of_injective (fun z : S.invariants A =>
    (⟨z.val.val,l z⟩ : S.F (root d) (C*(1+Nat.log 2 M)))) (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun q : S.F (root d) (C*(1+Nat.log 2 M)) => q.val) h)))
end Series

end
end GS
