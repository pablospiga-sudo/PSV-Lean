module

public import PSV.Intersection

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

def rot (g : S.HH) : S.D ≃* S.D :=
  { toEquiv := g.val.2
    map_mul' := (S.automorphism g.property).2 }

lemma rot_mul (a b : S.HH) (z : S.D) : S.rot (a*b) z = S.rot a (S.rot b z) := rfl
lemma rot_inv (a : S.HH) (z : S.D) : S.rot a⁻¹ (S.rot a z) = z :=
  a.val.2.symm_apply_apply z
lemma rot_cancel (a : S.HH) (z : S.D) : S.rot a (S.rot a⁻¹ z) = z :=
  a.val.2.apply_symm_apply z

def invariants (A : Subgroup S.HH) : Subgroup S.D where
  carrier := {z | ∀ a ∈ A, S.rot a z = z}
  one_mem' := fun a _ => map_one _
  mul_mem' := fun {x y} h k a m => by rw [map_mul,h a m,k a m]
  inv_mem' := fun {x} h a m => by rw [map_inv,h a m]

variable {A B : Subgroup S.HH} {g : S.HH} {z : S.D}
lemma fixed_under : z ∈ S.invariants A ↔ ∀ a ∈ A, S.rot a z = z := Iff.rfl

lemma rotate_fixed (g : S.HH) (m : z ∈ S.invariants A) (l : B ≤ cj g A) :
    S.rot g z ∈ S.invariants B := by
  intro b h
  obtain ⟨k,w,rfl⟩ := l h
  change S.rot (g*k*g⁻¹) (S.rot g z) = _
  rw [rot_mul,rot_inv,rot_mul,S.fixed_under.mp m _ w]

lemma force_common (z : S.D) (x : Node d)
    (t : StarTransitiveAt (tree d) (((S.fixed z).subgroupOf S.HH).map S.rho) x) :
    S.Active x (S.fixed z) := by
  intro y w h k
  obtain ⟨_,⟨a,m,rfl⟩,b,r⟩ := t y w h k
  exact ⟨a.val,m,b,r⟩

lemma source (p : S.Substantial A) : ∃ a ∈ A, ∃ x, S.ActiveAt (S.rho a) x := by
  have n : ¬ Thin (A.map S.rho) := thick_of_compact (p.compact.image S.rho_cont) p.large
  let U := S.B (root d) 1
  obtain ⟨g,m,f,j⟩ := kill_thin n (near_open (S.Bopen (root d) 1).2)
  have k : A.map S.rho ⊓ U ≠ ⊥ :=
    fun e => f (Subgroup.mem_bot.mp (e ▸ (show g ∈ A.map S.rho ⊓ U from ⟨m,j⟩)))
  obtain ⟨_,_,_,b,t,v,_,w⟩ := S.deep_active inf_le_right k
  obtain ⟨a,m,rfl⟩ := t.1
  exact ⟨a,m,v,w⟩

theorem conjugators (p : S.Substantial A) : ∃ f : Fin (2*d+1) → S.HH,
    ∀ z : S.D, (∀ i, z ∈ S.invariants (cj (f i) A)) → z = 1 := by
  classical
  obtain ⟨a,ma,v,hv⟩ := S.source p
  obtain ⟨g,hg⟩ := S.everywhere v (root d)
  have l := S.active_move hv g
  rw [hg] at l
  obtain ⟨m,e,⟨u,k,r⟩,w,q,s⟩ := l
  let j : stabilizer S.H (root d) := ⟨_,mem_stabilizer_iff.mpr e⟩
  have rel := S.pair
  rw [← S.local_pair.1,← S.local_pair.2] at rel
  have mem : starHom S.H_act (root d) S.label j ∈
      (S.smallH.subgroupOf (S.K (root d))).map (starHom S.H_act (root d) S.label) := ⟨j,m,rfl⟩
  have fix : starHom S.H_act (root d) S.label j (S.label ⟨u,k⟩) = S.label ⟨u,k⟩ := by
    rw [starHom_apply]; exact congrArg S.label (Subtype.ext r)
  have ne : starHom S.H_act (root d) S.label j ≠ 1 := by
    intro t
    have b := starHom_apply S.H_act _ S.label j ⟨w,q⟩
    rw [t,Equiv.Perm.one_apply] at b
    exact s (congrArg Subtype.val (S.label.injective b.symm))
  obtain ⟨c,hc⟩ := S.everywhere (root d) u
  obtain ⟨T,sz,conj,force⟩ := two_lists S.H_act S.label rel j mem ne fix c hc
  have move (t : T) : ∃ f : S.HH, S.rho (f*a*f⁻¹) = t.val := by
    obtain ⟨b,h⟩ := conj _ t.property
    obtain ⟨z,l⟩ := S.rho_surj (b*g)
    exact ⟨z,by rw [map_mul,map_mul,map_inv,l];simpa [j,mul_assoc] using h⟩
  choose f hf using move
  obtain ⟨ι⟩ : Nonempty (T ↪ Fin (2*d+1)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe];omega)
  let F := Function.extend ι f (fun _ => 1)
  refine ⟨F,fun z t => ?_⟩
  have sub : (T : Set S.H) ⊆ ((S.fixed z).subgroupOf S.HH).map S.rho := by
    intro b m
    let j : T := ⟨b,m⟩
    have v := t (ι j)
    rw [show F (ι j) = f j from ι.injective.extend_apply f _ j] at v
    exact ⟨_,⟨(f j*a*(f j)⁻¹).property,S.fixed_under.mp v _ (cj_in _ ma)⟩,hf j⟩
  obtain ⟨l,r⟩ := force _ sub
  exact S.common_fixed k z (S.force_common z _ l) (S.force_common z _ r)

end Series
end
end PSV
