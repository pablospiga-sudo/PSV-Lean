module

public import GS.Intersection

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
namespace Series
variable {d : Degrees} {h n i j : ℕ} {c : PairCode d}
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

lemma central_transfer (x : Node d) (z : S.D) (m : S.Active x (S.fixed z)) :
    ∀ᶠ i in along, StarTransitiveAt (tree d)
      (centralizer ({S.rep z.val i} : Set (S.term i).G)) x := by
  have t : ∀ᶠ i in along, ∀ y ∈ (tree d).neighborSet x, ∀ w ∈ (tree d).neighborSet x,
      ∃ g : (S.term i).G, g ∈ centralizer ({S.rep z.val i} : Set (S.term i).G) ∧
        g • x = x ∧ g • y = w := by
    apply (eventually_all_finite (S.star_finite x)).mpr
    intro y hy
    apply (eventually_all_finite (S.star_finite x)).mpr
    intro w hw
    obtain ⟨a,⟨⟨g,r,_⟩,k⟩,b,e⟩ := m y w hy hw
    have h := (S.transfer r (.inr (z,z))).mp (show a.2 z = z from k)
    filter_upwards [h,r.1 x,r.1 y] with i q u v
    exact ⟨g i,mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp q),u.trans b,v.trans e⟩
  exact t.mono fun _ h y w hy hw => h y hy w hw

theorem fixed_side (y : Node d) (z : S.D)
    (r : ∀ x, (tree d).Adj y x → S.Active x (S.fixed z)) : z = 1 := by
  obtain ⟨i,m⟩ := (S.at_F y).mp z.property
  apply Subtype.ext
  apply S.rep_eq.mp
  have t := (eventually_all_finite (S.star_finite y)).mpr
    (fun x hx => S.central_transfer x z (r x hx))
  filter_upwards [t,S.invisible m y,S.rep_one] with n a b u
  let T := S.term n
  exact (detect_one_side T.D.act (biregular_tree d).connected S.br
    (centralizer ({S.rep z.val n} : Set T.G)) (fun v h => a v h) b
    (mem_centralizer_iff.mpr fun _ h => mem_centralizer_singleton_iff.mp h) S.near_node).trans u.symm

lemma limit_list {a : S.H} (e : (tree d).Adj x y) (m₀ : a ∈ S.smallH)
    (ex : a • x = x) (ey : a • y = y) (q : (tree d).Adj x w) (s : a • w ≠ w) :
    ∃ T : Finset S.H, T.card ≤ cost (cap d) ∧
      (∀ k ∈ T, ∃ b : S.H, b*a*b⁻¹ = k) ∧
      ∀ N : Subgroup S.H, (T : Set S.H) ⊆ N → ∀ v, (tree d).Adj y v → StarTransitiveAt (tree d) N v := by
  classical
  obtain ⟨l,rel⟩ := S.local_pair x
  have bd := cap_ge d (colour x)
  let k : stabilizer S.H x := ⟨a,mem_stabilizer_iff.mpr ex⟩
  have mem : starHom S.H_act x l k ∈ (S.smallH.subgroupOf (stabilizer S.H x)).map (starHom S.H_act x l) :=
    Subgroup.mem_map.mpr ⟨k,m₀,rfl⟩
  have fix : starHom S.H_act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext ey)
  have ne : starHom S.H_act x l k ≠ 1 := by
    intro t
    have b := starHom_apply S.H_act _ l k ⟨w,q⟩
    rw [t,Equiv.Perm.one_apply] at b
    exact s (congrArg Subtype.val (l.injective b.symm))
  obtain ⟨B,hB,conjs,trans⟩ := lift_list S.H_act l (rel.dichotomy.resolve_right
    (fun f => ne (f _ mem _ fix))) k mem ne fix
  obtain ⟨j,_⟩ := S.local_pair y
  let m := d (colour y)
  have md := cap_ge d (colour y)
  have each (i : Fin m) : ∃ t : S.H, t • y = y ∧ t • x = (j.symm i).val := by
    obtain ⟨t,_,r⟩ := S.Hstar y x _ e.symm (j.symm i).property
    exact ⟨t,r⟩
  choose t ty tx using each
  let F (i : Fin m) := B.image (fun s => t i * s * (t i)⁻¹)
  let T := Finset.univ.biUnion F
  refine ⟨T,?_,?_,?_⟩
  · have size (i : Fin m) : (F i).card ≤ cap d-1 :=
      Finset.card_image_le.trans (hB.trans (Nat.sub_le_sub_right bd _))
    apply Finset.card_biUnion_le.trans
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at q
    exact q.trans (Nat.mul_le_mul_right _ md)
  · intro s hs
    obtain ⟨i,_,u⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp u
    obtain ⟨g,rfl⟩ := conjs b hb
    exact ⟨t i*g.val,by
      simp only [mul_inv_rev,mul_assoc]; rfl⟩
  intro N sub v hv
  obtain ⟨i,r⟩ := j.symm.surjective ⟨v,hv⟩
  have eq : t i • x = v := (tx i).trans (congrArg Subtype.val r)
  let R := N.comap (MulAut.conj (t i)).toMonoidHom
  have incl : (B : Set S.H) ⊆ R := by
    intro b hb
    change t i * b * (t i)⁻¹ ∈ N
    exact sub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩)
  subst v
  intro u w hu hw
  have back (z : Node d) (hz : (tree d).Adj (t i • x) z) : (tree d).Adj x ((t i)⁻¹ • z) := by
    apply (S.H_act (t i) _ _).mpr
    rwa [smul_inv_smul]
  obtain ⟨g,hg,gx,gw⟩ := trans R incl _ _ (back u hu) (back w hw)
  refine ⟨t i * g * (t i)⁻¹,hg,?_,?_⟩
  · rw [mul_smul,mul_smul,inv_smul_smul,gx]
  rw [mul_smul,mul_smul,gw,smul_inv_smul]

theorem conjugators (p : S.Substantial A) : ∃ f : Fin (cost (cap d)+1) → S.HH,
    ∀ z : S.D, (∀ i, z ∈ S.invariants (cj (f i) A)) → z = 1 := by
  classical
  obtain ⟨a,ma,v,hv⟩ := S.source p
  obtain ⟨m,e,⟨u,k,r⟩,w,q,s⟩ := hv
  obtain ⟨T,sz,conj,force⟩ := S.limit_list k m e r q s
  have move (t : T) : ∃ f : S.HH, S.rho (f*a*f⁻¹) = t.val := by
    obtain ⟨b,h⟩ := conj _ t.property
    obtain ⟨z,l⟩ := S.rho_surj b
    exact ⟨z,by rw [map_mul,map_mul,map_inv,l];exact h⟩
  choose f hf using move
  obtain ⟨ι⟩ : Nonempty (T ↪ Fin (cost (cap d)+1)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe];omega)
  let F := Function.extend ι f (fun _ => 1)
  refine ⟨F,fun z t => ?_⟩
  have sub : (T : Set S.H) ⊆ ((S.fixed z).subgroupOf S.HH).map S.rho := by
    intro b m
    let j : T := ⟨b,m⟩
    have v := t (ι j)
    rw [show F (ι j) = f j from ι.injective.extend_apply f _ j] at v
    exact ⟨_,⟨(f j*a*(f j)⁻¹).property,S.fixed_under.mp v _ (cj_in _ ma)⟩,hf j⟩
  exact S.fixed_side u z fun x j => S.force_common z x (force _ sub x j)

end Series
end
end GS
