module

public import GS.Factors

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
open Filter Topology
open scoped commutatorElement
noncomputable section
variable {G : Type u} [Group G] {A B C U W : Subgroup G} {a b g : G}
variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma compact_cover {s : Set G} (c : IsCompact s) {p : G → Prop}
    (h : ∀ᶠ g in 𝓝 1, p g) :
    ∃ t : Finset G, (∀ a ∈ t, a ∈ s) ∧ ∀ x ∈ s, ∃ a ∈ t, p (a⁻¹*x) := by
  obtain ⟨t,m,w⟩ := c.elim_nhds_subcover (fun a => {x | p (a⁻¹*x)})
    (fun a _ => ((continuous_const.mul continuous_id).tendsto' a 1 (inv_mul_cancel a)).eventually h)
  exact ⟨t,m,fun _ u => by obtain ⟨i,h,k⟩ := Set.mem_iUnion₂.mp (w u); exact ⟨i,h,k⟩⟩

lemma finite_values {s : Set G} (c : IsCompact s) {Y : Type v} (f : G → Y)
    (h : ∀ᶠ g in 𝓝 (1 : G), ∀ a, f (a*g) = f a) : (f '' s).Finite := by
  obtain ⟨t,_,e⟩ := compact_cover c h
  apply (t.finite_toSet.image f).subset
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨a,l,r⟩ := e x m
  exact ⟨a,l,by simpa using (r a).symm⟩

lemma LocN.orbit {s : Set G} (h : LocN A) (c : IsCompact s) :
    ((fun g => cj g A) '' s).Finite :=
  finite_values c _ (h.mono fun _ m a => by rw [cj_mul,cj_id m])

lemma CO.small (c : CO U) (l : LocN A) :
    ∃ W ≤ U, CO W ∧ Inside U W ∧ W ≤ normalizer (A : Set G) := by
  let T := (fun g => cj g A) '' (U : Set G)
  have f : T.Finite := l.orbit c.1
  let W := U ⊓ sInf ((fun B : Subgroup G => normalizer (B : Set G)) '' T)
  have iff (g : G) : g ∈ W ↔ g ∈ U ∧ ∀ B ∈ T, g ∈ normalizer (B : Set G) := by
    simp [W,Subgroup.mem_sInf]
  have o : IsOpen (W : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have p : ∀ᶠ g in 𝓝 (1 : G), ∀ B ∈ T, g ∈ normalizer (B : Set G) :=
      (eventually_all_finite f).mpr (by rintro _ ⟨a,_,rfl⟩;exact l.conj a)
    exact ((near_open c.2).and p).mono fun g h => (iff g).mpr h
  have n (a : G) (ha : a ∈ U) : cj a W ≤ W := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,v⟩ := (iff g).mp hg
    refine (iff _).mpr ⟨mul_mem (mul_mem ha u) (inv_mem ha),?_⟩
    rintro _ ⟨b,hb,rfl⟩
    have z := norm_conj a (v _ ⟨a⁻¹*b,mul_mem (inv_mem ha) hb,rfl⟩)
    rw [← cj_mul,mul_inv_cancel_left] at z
    exact z
  exact ⟨W,inf_le_left,⟨c.1.of_isClosed_subset (W.isClosed_of_isOpen o) inf_le_left,o⟩,
    ⟨inf_le_left,fun _ h => norm_of_cj (n _ h) (n _ (inv_mem h))⟩,
    fun _ h => ((iff _).mp h).2 A ⟨1,U.one_mem,cj_one A⟩⟩

lemma CO.cut (c : CO U) (o : IsOpen (A : Set G)) : CO (U ⊓ A) :=
  ⟨c.1.inter_right (A.isClosed_of_isOpen o),c.2.inter o⟩

omit [IsTopologicalGroup G] in
lemma CO.loc (c : CO U) : LocN U := open_loc c.2

lemma CO.mid_normal (c : CO U) (l : LocN A) (b : Ab A)
    (d : ¬ Thin A) {V : Subgroup G} (a : A ≤ V) (v : Inside U V) :
    ∃ B ≤ V, B ≠ ⊥ ∧ Ab B ∧ Inside U B := by
  obtain ⟨W,_,co,n,r⟩ := c.small l
  let F := W ⊓ A
  have j : Inside W F :=
    ⟨inf_le_left,fun _ h => norm_inf (le_normalizer h) (r h)⟩
  let T := (fun g => cj g F) '' (U : Set G)
  have tf : T.Finite := (co.loc.inf l).orbit c.1
  have good : ∀ J ∈ T, Inside W J ∧ Ab J := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨j.move (n.2 hg),ab_cj (ab_mono inf_le_right b) _⟩
  have sub : sSup T ≤ V := by
    apply sSup_le
    rintro _ ⟨g,hg,rfl⟩
    exact (cj_mono g (show F ≤ V from inf_le_right.trans a)).trans_eq (cj_id (v.2 hg))
  have norm : U ≤ normalizer ((sSup T : Subgroup G) : Set G) := by
    apply norm_family
    rintro g hg _ ⟨k,hk,rfl⟩
    exact ⟨g*k,mul_mem hg hk,cj_mul _ _ _⟩
  obtain ⟨x,hx,nx,p⟩ := kill_thin d (near_open co.2)
  have ne : sSup T ≠ ⊥ := by
    have e : x ∈ sSup T := le_sSup (show F ∈ T from ⟨1,one_mem _,cj_one F⟩) ⟨p,hx⟩
    exact fun eq => nx (Subgroup.mem_bot.mp (eq ▸ e))
  exact ⟨mid (sSup T),inf_le_left.trans sub,center_factors tf good le_rfl le_normalizer ne,
    ab_mid _,⟨inf_le_left.trans (sub.trans v.1),fun _ h => norm_mid (norm h)⟩⟩
end
end GS
