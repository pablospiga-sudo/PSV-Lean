module

public import GS.Quiet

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

abbrev Ab (A : Subgroup G) := A ≤ centralizer (A : Set G)
abbrev mid (A : Subgroup G) := A ⊓ centralizer (A : Set G)

lemma ab_mono (l : A ≤ B) (h : Ab B) : Ab A := l.trans (h.trans (centralizer_le l))
lemma ab_mid (A : Subgroup G) : Ab (mid A) :=
  inf_le_right.trans (centralizer_le (show mid A ≤ A from inf_le_left))
lemma ab_cj (h : Ab A) (g : G) : Ab (cj g A) := (cj_mono g h).trans (cj_cent g A)

lemma norm_cent (h : g ∈ normalizer (A : Set G)) :
    g ∈ normalizer (centralizer (A : Set G) : Set G) := by
  have t {b : G} (_m : b ∈ normalizer (A : Set G)) := cj_cent b A
  exact norm_of_cj (by simpa only [cj_id h] using t h)
    (by simpa only [cj_id (inv_mem h)] using t (inv_mem h))

lemma norm_mid (h : g ∈ normalizer (A : Set G)) : g ∈ normalizer (mid A : Set G) :=
  norm_inf h (norm_cent h)

lemma cj_sup_le {T : Set (Subgroup G)} (h : ∀ F ∈ T, cj g F ≤ B) : cj g (sSup T) ≤ B :=
  map_le_iff_le_comap.mpr (sSup_le fun F m => map_le_iff_le_comap.mp (h F m))

lemma norm_family {T : Set (Subgroup G)} (h : ∀ g ∈ U, ∀ F ∈ T, cj g F ∈ T) :
    U ≤ normalizer ((sSup T : Subgroup G) : Set G) := by
  have u (a : G) (ha : a ∈ U) : cj a (sSup T) ≤ sSup T :=
    cj_sup_le fun _ m => le_sSup (h a ha _ m)
  exact fun _ ha => norm_of_cj (u _ ha) (u _ (inv_mem ha))

lemma live_elem (ne : A ≠ ⊥) : ∃ a ∈ A, a ≠ 1 := by
  by_contra! h
  exact ne ((Subgroup.eq_bot_iff_forall _).mpr h)

/-- Maximise the set of factors containing a nonidentity element.
A nontrivial commutator with another factor would strictly enlarge this set. -/
theorem center_factors {T : Set (Subgroup G)} (fin : T.Finite)
    (factors : ∀ F ∈ T, Inside U F ∧ Ab F)
    (l : A ≤ sSup T) (n : sSup T ≤ normalizer (A : Set G)) (ne : A ≠ ⊥) :
    mid A ≠ ⊥ := by
  let S (x : G) := {F ∈ T | x ∈ F}
  let M := {s | ∃ x ∈ A, x ≠ 1 ∧ s = S x}
  have sub : M ⊆ 𝒫 T := by rintro _ ⟨_,_,_,rfl⟩ _ h; exact h.1
  obtain ⟨a,ma,na⟩ := live_elem ne
  obtain ⟨s,⟨x,hx,nx,rfl⟩,maxi⟩ := (fin.powerset.subset sub).exists_maximal
    ⟨S a,a,ma,na,rfl⟩
  have cent : sSup T ≤ centralizer ({x} : Set G) := by
    refine sSup_le fun F m y hy => mem_centralizer_singleton_iff.mpr ?_
    have f := factors F m
    by_contra no
    have mem : y ∈ sSup T := le_sSup m hy
    have h : ⁅y,x⁆ ∈ A := comm_of_norm (n mem) hx
    have more : S ⁅y,x⁆ ⊆ S x := maxi
      ⟨_,h,mt commutatorElement_eq_one_iff_commute.mp no,rfl⟩ (fun J u =>
        ⟨u.1,comm_of_norm ((factors J u.1).1.2 (f.1.1 hy)) u.2⟩)
    have k : x ∈ U := sSup_le (fun J mj => (factors J mj).1.1) (l hx)
    exact no (mem_centralizer_iff.mp (f.2 (more (show F ∈ S ⁅y,x⁆ from
      ⟨m,comm_in hy (f.1.2 k)⟩)).2) y hy)
  exact fun e => nx (Subgroup.mem_bot.mp (e ▸ (show x ∈ mid A from
    ⟨hx,mem_centralizer_iff.mpr fun _ m => (mem_centralizer_singleton_iff.mp (cent (l m))).eq⟩)))

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
lemma abelian_last (n : LocN A) (ne : A ≠ ⊥) (sol : Group.IsSolvable A) :
    ∃ B ≤ A, LocN B ∧ B ≠ ⊥ ∧ Ab B := by
  classical
  let f (i : ℕ) := (Subgroup.derivedSeries A i).map A.subtype
  have start : f 0 = A := by simp [f,Subgroup.map_top]
  have step (i : ℕ) : f (i+1) = ⁅f i,f i⁆ := by
    unfold f
    rw [Subgroup.derivedSeries_succ,map_commutator]
  have norm (i : ℕ) : LocN (f i) := by
    induction i with
    | zero => rwa [start]
    | succ i ih =>
      rw [step]
      exact ih.mono fun g m => norm_iff.mpr (by
        change Subgroup.map _ _ = _
        rw [map_commutator];change ⁅cj g (f i),cj g (f i)⁆ = _
        rw [cj_id m])
  have ex : ∃ i, f i = ⊥ := by
    obtain ⟨i,e⟩ := (Group.isSolvable_def _).mp sol
    exact ⟨i,by simp [f,e]⟩
  have pos : Nat.find ex ≠ 0 := fun h =>
    ne (start.symm.trans (h ▸ Nat.find_spec ex))
  let i := Nat.find ex - 1
  refine ⟨f i, map_subtype_le _,norm i,Nat.find_min ex (show i < Nat.find ex by unfold i; omega),
    commutator_eq_bot_iff_le_centralizer.mp ?_⟩
  rw [← step,show i+1 = Nat.find ex by unfold i;omega]
  exact Nat.find_spec ex
end
end GS
