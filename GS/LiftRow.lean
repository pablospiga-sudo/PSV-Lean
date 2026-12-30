module

public import GS.DisjointRows

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def inversePart (V : Subgroup S.H) (J : Subgroup S.Bar) := V ⊓ J.comap S.proj

lemma inverse_image {V : Subgroup S.H} {J : Subgroup S.Bar} (h : J ≤ V.map S.proj) :
    (S.inversePart V J).map S.proj = J := by
  apply le_antisymm
  · exact map_le_iff_le_comap.mpr inf_le_right
  intro b m
  obtain ⟨a,u,rfl⟩ := h m
  exact ⟨a,⟨u,m⟩,rfl⟩

lemma inverse_unique {V A : Subgroup S.H} {J : Subgroup S.Bar}
    (v : V ≤ S.B x 1) (k : A ≤ S.B x 1) (h : J ≤ V.map S.proj) (m : A.map S.proj = J) :
    A = S.inversePart V J := by
  have eq := m.trans (S.inverse_image h).symm
  have l : S.inversePart V J ≤ S.B x 1 := inf_le_left.trans v
  ext a
  constructor
  · intro ma
    have e : S.proj a ∈ (S.inversePart V J).map S.proj := eq ▸ ⟨a,ma,rfl⟩
    obtain ⟨b,mb,r⟩ := e
    exact (S.proj_inj (S.delta_B x) (l mb) (k ma) r) ▸ mb
  · intro ma
    have e : S.proj a ∈ A.map S.proj := eq.symm ▸ ⟨a,ma,rfl⟩
    obtain ⟨b,mb,r⟩ := e
    exact (S.proj_inj (S.delta_B x) (k mb) (l ma) r) ▸ mb

lemma project_cj (s : S.H) (A : Subgroup S.H) :
    (cj s A).map S.proj = cj (S.proj s) (A.map S.proj) := by
  unfold cj
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1

lemma inverse_good {V : Subgroup S.H} {J : Subgroup S.Bar} (v : CO V)
    (l : LocN J) (c : IsCompact (J : Set S.Bar)) :
    LocN (S.inversePart V J) ∧ IsCompact (S.inversePart V J : Set S.H) :=
  ⟨v.loc.inf (l.comap S.project_cont),v.1.inter_right (c.isClosed.preimage S.project_cont)⟩

theorem impossible_row (g : S.Bar) (D : Subgroup S.Bar) (l : LocN D) (n : Infinite D)
    (comm : ∀ i j : ℕ, i ≠ j → cj (g^i) D ≤ centralizer (cj (g^j) D : Set S.Bar))
    (small : ∀ V : Subgroup S.Bar, IsOpen (V : Set S.Bar) → ∀ᶠ i : ℕ in atTop, cj (g^i) D ≤ V) :
    False := by
  let o := root d
  let B₁ := S.B o 1
  obtain ⟨s,rfl⟩ := S.project_surj g
  let V := B₁ ⊓ B₁.comap (MulAut.conj s).toMonoidHom
  have v : CO V := (S.Bopen o 1).cut (A := B₁.comap (MulAut.conj s).toMonoidHom)
    ((S.Bopen o 1).2.preimage (show Continuous (fun x : S.H => s*x*s⁻¹) from
      (continuous_const.mul continuous_id).mul_const _))
  obtain ⟨i,h⟩ := eventually_atTop.mp (small _ (S.proj_CO v).2)
  let J (j : ℕ) := cj (S.proj s ^ (j+i)) D
  let A := S.inversePart V (J 0)
  have cut (j : ℕ) : J j ≤ V.map S.proj := h _ (Nat.le_add_left _ _)
  have lift (j : ℕ) : cj (s^j) A = S.inversePart V (J j) := by
    induction j with
    | zero => rw [pow_zero,cj_one]
    | succ j ih =>
      rw [pow_succ',cj_mul,ih]
      refine S.inverse_unique (x := o) inf_le_left ?_ (cut _) ?_
      · rintro _ ⟨a,m,rfl⟩
        exact m.1.2
      rw [S.project_cj,S.inverse_image (cut j)]
      unfold J
      rw [← cj_mul,← pow_succ',Nat.succ_add]
  have sub (j : ℕ) : cj (s^j) A ≤ S.B o 1 := by rw [lift];exact inf_le_left.trans inf_le_left
  have pair (j k : ℕ) (e : j ≠ k) :
      cj (s^j) A ≤ centralizer (cj (s^k) A : Set S.H) := by
    intro a ma
    apply mem_centralizer_iff.mpr
    intro b mb
    apply S.proj_inj (S.delta_B o) (B₁.mul_mem (sub _ mb) (sub _ ma)) (B₁.mul_mem (sub _ ma) (sub _ mb))
    rw [map_mul,map_mul]
    rw [lift] at ma mb
    exact mem_centralizer_iff.mp (comm (j+i) (k+i) (by omega) ma.2) _ mb.2
  have sol := S.no_row o A s (fun j => (sub j).trans_eq (S.Bone o)) pair
  have loc : LocN A := v.loc.inf ((l.conj _).comap S.project_cont)
  have k := S.no_soluble (show A ≤ S.B o 1 from inf_le_left.trans inf_le_left) loc sol
  have bot : J 0 = ⊥ := (S.inverse_image (cut 0)).symm.trans (by unfold A at k; rw [k,Subgroup.map_bot])
  have ne : D ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot D).mp (by let _ := n;infer_instance)
  exact cj_ne _ ne bot
end Series
end
end GS
