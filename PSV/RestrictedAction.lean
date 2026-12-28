module

public import PSV.Transfer

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
variable {V : Type u} {G : Type v} [Group G] [MulAction G V]
variable {A B C X : Subgroup G} {x y z : V} {g : G}

variable {j : ℕ} {η : Fin j → V} {s t : Equiv.Perm (Fin j)}
def Records (η : Fin j → V) (g : G) (s : Equiv.Perm (Fin j)) :=
  ∀ i, g • η i = η (s i)

lemma Records.mul {h : G} (l : Records η g s) (p : Records η h t) : Records η (g*h) (s*t) :=
  fun i => by rw [mul_smul,p i,l (t i)];rfl
lemma Records.inv (p : Records η g s) : Records η g⁻¹ s⁻¹ :=
  fun i => inv_smul_eq_iff.mpr (by rw [p];simp)
lemma Records.only (k : Function.Injective η) (p : Records η g s) (q : Records η g t) : s = t :=
  Equiv.ext fun i => k ((p i).symm.trans (q i))

def Represents (η : Fin j → V) (X : Subgroup G) (P : Subgroup (Equiv.Perm (Fin j))) :=
  (∀ g ∈ X, ∃ s ∈ P, Records η g s) ∧ (∀ s ∈ P, ∃ g ∈ X, Records η g s)

theorem StarPair.image (h : StarPair X C y) (i : Function.Injective η) (r : Set.range η = sweep X y)
    {P Q : Subgroup (Equiv.Perm (Fin j))} (p : Represents η X P) (q : Represents η C Q) :
    Relative P Q := by
  have move (s : Fin j) : η s ∈ sweep X y := r ▸ Set.mem_range_self _
  have full {B : Subgroup G} {R : Subgroup (Equiv.Perm (Fin j))}
      (a : sweep X y ⊆ sweep B y) (b : ∀ g ∈ B, ∃ u ∈ R, Records η g u) : Transitive R := by
    intro x z
    obtain ⟨g,m,d⟩ := sweep_between (a (move x)) (a (move z))
    obtain ⟨u,n,l⟩ := b g m
    exact ⟨u,n,i ((l x).symm.trans d)⟩
  have incl {g : G} {x} (a : g ∈ C) (b : Records η g x) : x ∈ Q := by
    obtain ⟨u,n,l⟩ := q.1 g a
    rwa [b.only i l]
  refine ⟨?_,?_,full h.full q.1,?_⟩
  · intro s m
    obtain ⟨g,k,l⟩ := q.2 _ m
    obtain ⟨u,n,z⟩ := p.1 g (h.normal.1 k)
    rwa [l.only i z]
  · intro s m t n
    obtain ⟨g,k,l⟩ := p.2 _ m
    obtain ⟨b,j,z⟩ := q.2 _ n
    exact incl ((mem_normalizer_iff.mp (h.normal.2 k) _).mp j) ((l.mul z).mul l.inv)
  intro R a n
  by_cases u : Semiregular R
  · exact Or.inr u
  unfold Semiregular at u
  push Not at u
  obtain ⟨s,m,k,f,ne⟩ := u
  let B : Subgroup G :=
    { carrier := {g | g ∈ C ∧ ∃ t ∈ R, Records η g t}
      one_mem' := ⟨one_mem _,1,one_mem _,fun _ => one_smul _ _⟩
      mul_mem' := by
        rintro _ _ ⟨v,t,l,w⟩ ⟨z,s,j,d⟩
        exact ⟨mul_mem v z,t*s,mul_mem l j,w.mul d⟩
      inv_mem' := by
        rintro _ ⟨v,t,l,w⟩
        exact ⟨inv_mem v,t⁻¹,inv_mem l,w.inv⟩ }
  have inside : X ≤ normalizer (B : Set G) := by
    have z {g : G} (l : g ∈ X) : cj g B ≤ B := by
      obtain ⟨w,j,r⟩ := p.1 g l
      rintro _ ⟨b,⟨d,t,k,v⟩,rfl⟩
      exact ⟨(mem_normalizer_iff.mp (h.normal.2 l) _).mp d,_,n _ j _ k,(r.mul v).mul r.inv⟩
    exact fun _ l => norm_of_cj (z l) (z (inv_mem l))
  obtain ⟨g,d,z⟩ := q.2 _ (a m)
  have ex : ∃ t, s t ≠ t := by
    by_contra! e
    exact ne (Equiv.ext e)
  obtain ⟨t,w⟩ := ex
  have l : Changes g (sweep X y) :=
    ⟨⟨η k,move _,by rw [z k,f]⟩,η t,move _,fun f => w (i ((z t).symm.trans f))⟩
  exact Or.inl (full (h.force B (fun _ m => m.1) inside g ⟨d,s,m,z⟩ l) (fun _ m => m.2))

variable {H : Type w} [Group H] [MulAction H V]
def SameOn (Y : Set V) (A : Subgroup G) (B : Subgroup H) :=
  (∀ a ∈ A, ∃ b ∈ B, agreesOn Y a b) ∧ (∀ b ∈ B, ∃ a ∈ A, agreesOn Y b a)

lemma SameOn.transfer {Y : Set V} {B : Subgroup H} (e : SameOn Y A B)
    (r : Set.range η = Y) {P} (p : Represents η B P) : Represents η A P := by
  have l (k) : η k ∈ Y := r ▸ Set.mem_range_self _
  constructor
  · intro a m
    obtain ⟨b,u,v⟩ := e.1 _ m
    obtain ⟨s,t,j⟩ := p.1 _ u
    exact ⟨s,t,fun i => (v _ (l i)).trans (j i)⟩
  intro s t
  obtain ⟨b,u,v⟩ := p.2 _ t
  obtain ⟨a,m,w⟩ := e.2 _ u
  exact ⟨a,m,fun i => (w _ (l i)).symm.trans (v i)⟩

lemma SameOn.sweeps {B : Subgroup H} (e : SameOn (sweep A y) A B) :
    sweep B y = sweep A y := by
  have i := sweep_self A y
  ext z
  constructor
  · rintro ⟨b,m,rfl⟩
    obtain ⟨a,n,j⟩ := e.2 _ m
    exact ⟨a,n,(j _ i).symm⟩
  rintro ⟨a,m,rfl⟩
  obtain ⟨b,n,j⟩ := e.1 _ m
  exact ⟨b,n,(j _ i).symm⟩

end
end PSV
