module
public import GS.Geometry
public import GS.Prime

/-! A list at y consists of short lists based at all its neighbours.
Its centraliser is tested in the stabiliser of y alone. -/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {G : Type v} [Group G] {K E M N H : Subgroup G} {p q : ℕ}
variable {V : Type u} [MulAction G V] {Γ : SimpleGraph V} {A : Subgroup G}
variable {d i j r : ℕ} {x y u w z : V}


def cost (d : ℕ) := d * (d-1)
def rate (d : ℕ) := 4 * cost d

theorem trivial_at [FaithfulSMul G V] (c : Γ.Connected) (p : Preserves Γ G)
    (br : Branch Γ) (e : Γ.Adj x y) (S : Finset G)
    (T : ∀ N : Subgroup G, (S : Set G) ⊆ N →
      ∀ v, Γ.Adj y v → StarTransitiveAt Γ N v)
    (z : G) (f : z • y = y) (k : ∀ s ∈ S, Commute s z) : z = 1 := by
  let H := centralizer ({z} : Set G)
  have incl : (S : Set G) ⊆ H := fun s h => mem_centralizer_singleton_iff.mpr (k s h)
  have m : z ∈ centralizer (H : Set G) :=
    mem_centralizer_iff.mpr fun _ h => mem_centralizer_singleton_iff.mp h
  apply detect_one_side p c br H (T H incl) f m
  refine spread c (P := fun x => ∃ y, Γ.Adj x y) (x := x) ⟨y,e⟩ ?_
  exact fun a b h _ => ⟨a,h.symm⟩

namespace Data
variable (D : Data Γ A d)
include D

theorem lists {a : G} (e : Γ.Adj x y) (he : a ∈ arcGroup A x y)
    (ns : a ∉ ballKernel Γ A x 1) :
    ∃ S : Finset G, S.card ≤ cost d ∧
      (∀ s ∈ S, ∃ g t : G, g • x = x ∧ t • y = y ∧
        (t*g) * a * (t*g)⁻¹ = s) ∧
      ∀ N : Subgroup G, (S : Set G) ⊆ N → ∀ v, Γ.Adj y v → StarTransitiveAt Γ N v := by
  classical
  obtain ⟨b,bd,l,rel⟩ := D.pair x
  let k : stabilizer G x := ⟨a,he.2.1⟩
  have mem : starHom D.act x l k ∈ (A.subgroupOf (stabilizer G x)).map (starHom D.act x l) :=
    Subgroup.mem_map.mpr ⟨k,he.1,rfl⟩
  have fix : starHom D.act x l k (l ⟨y,e⟩) = l ⟨y,e⟩ := by
    rw [starHom_apply]
    exact congrArg l (Subtype.ext (mem_stabilizer_iff.mp he.2.2))
  have ne := D.star_ne he ns l
  obtain ⟨B,hB,conjs,trans⟩ := lift_list D.act l (rel.dichotomy.resolve_right
    (fun f => ne (f _ mem _ fix))) k mem ne fix
  obtain ⟨m,md,⟨j⟩⟩ := D.label y
  have each (i : Fin m) : ∃ t : G, t • y = y ∧ t • x = (j.symm i).val := by
    obtain ⟨t,_,r⟩ := D.star y x _ e.symm (j.symm i).property
    exact ⟨t,r⟩
  choose t ty tx using each
  let F (i : Fin m) := B.image (fun s => t i * s * (t i)⁻¹)
  let S := Finset.univ.biUnion F
  refine ⟨S,?_,?_,?_⟩
  · have size (i : Fin m) : (F i).card ≤ d-1 :=
      Finset.card_image_le.trans (hB.trans (Nat.sub_le_sub_right bd _))
    apply Finset.card_biUnion_le.trans
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at q
    exact q.trans (Nat.mul_le_mul_right _ md)
  · intro s hs
    obtain ⟨i,_,u⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp u
    obtain ⟨g,rfl⟩ := conjs b hb
    exact ⟨g.val,t i,mem_stabilizer_iff.mp g.property,ty i,by
      simp only [mul_inv_rev,mul_assoc]; rfl⟩
  intro N sub v hv
  obtain ⟨i,r⟩ := j.symm.surjective ⟨v,hv⟩
  have eq : t i • x = v := (tx i).trans (congrArg Subtype.val r)
  let R := N.comap (MulAut.conj (t i)).toMonoidHom
  have incl : (B : Set G) ⊆ R := by
    intro b hb
    change t i * b * (t i)⁻¹ ∈ N
    exact sub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩)
  subst v
  intro u w hu hw
  have back (z : V) (hz : Γ.Adj (t i • x) z) : Γ.Adj x ((t i)⁻¹ • z) := by
    apply (D.act (t i) _ _).mpr
    rwa [smul_inv_smul]
  obtain ⟨g,hg,gx,gw⟩ := trans R incl _ _ (back u hu) (back w hw)
  refine ⟨t i * g * (t i)⁻¹,hg,?_,?_⟩
  · rw [mul_smul,mul_smul,inv_smul_smul,gx]
  rw [mul_smul,mul_smul,gw,smul_inv_smul]

theorem list_bound [FaithfulSMul G V] [Finite H] (br : Branch Γ)
    {a : G} (e : Γ.Adj x y) (he : a ∈ arcGroup A x y) (ns : a ∉ ballKernel Γ A x 1)
    (sub : H ≤ stabilizer G y) {m : ℕ} (hm : 1 ≤ m)
    (small : ∀ g t : G, g • x = x → t • y = y → cl H ((t*g)*a*(t*g)⁻¹) ≤ m) :
    Nat.card H ≤ m ^ cost d := by
  classical
  obtain ⟨S,sz,C,T⟩ := D.lists e he ns
  let F (b : S) := centralizer ({b.val} : Set G)
  have trivial : (⨅ b : S, F b) ⊓ H = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    refine mem_bot.mpr (trivial_at D.conn D.act br e S T z
      (mem_stabilizer_iff.mp (sub hz.2)) ?_)
    exact fun b hb => (mem_centralizer_singleton_iff.mp ((iInf_le F ⟨b,hb⟩) hz.1)).symm
  have eq := relIndex_mul_card (⨅ b : S, F b) H
  rw [trivial,card_bot,mul_one] at eq
  rw [← eq]
  apply (relIndex_iInf_le F).trans
  calc
    _ ≤ ∏ _b : S, m := by
      apply Finset.prod_le_prod
      intro b _
      obtain ⟨g,t,hg,ht,h⟩ := C b.val b.property
      change cl H b.val ≤ m
      rw [← h]
      exact small g t hg ht
    _ ≤ _ := by simpa using Nat.pow_le_pow_right hm sz


end Data
end GS
