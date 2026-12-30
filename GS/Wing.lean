module

public import GS.Atom

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {a b : LC S.Bar} {g : S.H}
def holder (a : LC S.Bar) := (stabilizer S.Bar a).comap S.proj
def wing (a : LC S.Bar) := S.smallH ⊓ (LC.side a).comap S.proj
abbrev branch (a : LC S.Bar) (x : Node d) := S.wing a ⊓ S.K x

lemma holds : g ∈ S.holder a ↔ S.proj g • a = a := mem_stabilizer_iff
lemma holds_c : S.holder aᶜ = S.holder a := by
  ext g
  rw [S.holds,S.holds,LC.move_c,compl_inj_iff]
lemma holds_open (a : LC S.Bar) : IsOpen (S.holder a : Set S.H) :=
  a.open_fix.preimage S.project_cont

lemma wing_holds (a : LC S.Bar) : S.wing a ≤ S.holder a :=
  fun _ m => S.holds.mpr (LC.side_fix m.2)

lemma wing_move (a : LC S.Bar) (g : S.H) : cj g (S.wing a) = S.wing (S.proj g • a) := by
  rw [wing,cj_inf,cj_id (all_norm g),wing,← LC.side_norm]
  congr 1
  ext k
  rw [cj_iff,Subgroup.mem_comap,map_mul,map_mul,map_inv,Subgroup.mem_comap,cj_iff]

lemma wing_norm (a : LC S.Bar) : S.holder a ≤ normalizer (S.wing a : Set S.H) :=
  fun _ m => norm_iff.mpr (by rw [S.wing_move,S.holds.mp m])

lemma wing_omit (m : S.Atom a) (l : g ∉ S.holder a) : cj g (S.wing a) ≤ S.wing aᶜ := by
  rw [S.wing_move]
  exact inf_le_inf le_rfl (comap_mono (LC.side_anti (m.2.2 g (mt S.holds.mpr l))))

lemma wing_big (n : a ≠ ⊥) : ¬ Thin (S.wing a) := by
  intro t
  obtain ⟨i,u⟩ := S.Bbase (root d) t
  obtain ⟨_,⟨⟨k,b,rfl⟩,h⟩,ne,_⟩ := kill_thin (LC.rigid_large (S.proj_CO (S.Bopen (root d) i)) n)
    (Eventually.of_forall (fun _ => True.intro))
  exact ne (by rw [u k b ⟨b.1,h⟩,map_one])

lemma branch_compact (a : LC S.Bar) (x : Node d) : IsCompact (S.branch a x : Set S.H) := by
  have o : IsOpen (S.smallH : Set S.H) :=
    Subgroup.isOpen_mono (show S.B x 1 ≤ S.smallH from fun _ m => m.1) (S.Bopen x 1).2
  exact (S.Kopen x).1.inter_left ((S.smallH.isClosed_of_isOpen o).inter
    (a.val.perp.loc.closed_qc.preimage S.project_cont))

lemma wing_active (n : a ≠ ⊥) : ∃ v, ∃ k ∈ S.wing a, S.ActiveAt k v := by
  obtain ⟨k,m,ne,b⟩ := kill_thin (S.wing_big n) (near_open (S.Bopen (root d) 1).2)
  have l : S.wing a ⊓ S.B (root d) 1 ≠ ⊥ :=
    fun e => ne (mem_bot.mp (e ▸ (show k ∈ S.wing a ⊓ S.B (root d) 1 from ⟨m,b⟩)))
  obtain ⟨_,_,_,u,t,v,_,w⟩ := S.deep_active inf_le_right l
  exact ⟨v,u,t.1,w⟩

/-- Transitivity at the neighbours of just one vertex suffices for finite index. -/
lemma finite_side (y : Node d) (N : Subgroup S.H) (o : IsOpen (N : Set S.H))
    (p : ∀ z, (tree d).Adj y z → StarTransitiveAt (tree d) N z) : N.FiniteIndex := by
  let f : S.H → S.H ⧸ N := fun g => ↑g
  have k := finite_values (S.transport_compact y y).inv f
    ((near_open o).mono fun _ m b => QuotientGroup.eq.mpr (by simpa using N.inv_mem m))
  apply finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  apply k.subset
  rintro l _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective l
  obtain ⟨b,hb⟩ := same_side S.H_act N p (S.H_keep g⁻¹ y)
  have m : (b.val⁻¹*g⁻¹) • y = y := by rw [mul_smul,inv_smul_eq_iff]; exact hb.symm
  exact ⟨g*b.val,by rw [Set.mem_inv,mul_inv_rev];exact m,QuotientGroup.eq.mpr
    (by simp)⟩

lemma finite_two (e : (tree d).Adj x y) (N : Subgroup S.H) (o : IsOpen (N : Set S.H))
    (p : StarTransitiveAt (tree d) N x) (q : StarTransitiveAt (tree d) N y) : N.FiniteIndex := by
  have tr : ∀ z, StarTransitiveAt (tree d) N z := by
    have r : ∀ z, ∃ g ∈ N, g • z = x ∨ g • z = y := by
      refine spread (biregular_tree d).connected (x := x)
        (P := fun z => ∃ g ∈ N, g • z = x ∨ g • z = y)
        ⟨1,one_mem _,Or.inl (one_smul _ _)⟩ ?_
      rintro u v f ⟨g,m,h⟩
      have l := (S.H_act g _ _).mp f
      rcases h with k|k
      · rw [k] at l
        obtain ⟨b,n,_,t⟩ := p _ _ l e
        exact ⟨b*g,mul_mem n m,Or.inr (by rw [mul_smul,t])⟩
      · rw [k] at l
        obtain ⟨b,n,_,t⟩ := q _ _ l e.symm
        exact ⟨b*g,mul_mem n m,Or.inl (by rw [mul_smul,t])⟩
    intro z
    obtain ⟨g,h,b⟩ := r z
    have u : StarTransitiveAt (tree d) N (g • z) := b.elim (fun t => t.symm ▸ p) (fun t => t.symm ▸ q)
    simpa using move_star S.H_act (inv_mem h) u
  let f : S.H → S.H ⧸ N := fun g => ↑g
  have k := finite_values ((S.transport_compact x x).union (S.transport_compact x y)).inv f
    ((near_open o).mono fun _ m b => QuotientGroup.eq.mpr (by simpa using N.inv_mem m))
  apply finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  apply k.subset
  rintro l _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective l
  obtain ⟨b,m,u⟩ := S.two_orbits e N tr (g⁻¹ • x)
  exact ⟨g*b⁻¹,by rw [Set.mem_inv,mul_inv_rev,inv_inv];change _ • x = x ∨ _ • x = y
                  rw [mul_smul];exact u,QuotientGroup.eq.mpr (by simpa using m)⟩

end Series
end
end GS
