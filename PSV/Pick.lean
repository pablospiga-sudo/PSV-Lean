module

public import PSV.Omit

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
variable {V : Type u} {G : Type v} [Group G] [MulAction G V]
variable {A B C X : Subgroup G} {x y z : V} {g : G}

def sweep (A : Subgroup G) (y : V) := {v | ∃ a ∈ A, a • y = v}

lemma sweep_self (A : Subgroup G) (y : V) : y ∈ sweep A y := ⟨1,one_mem _,one_smul _ _⟩
lemma sweep_mono (l : A ≤ B) (y : V) : sweep A y ⊆ sweep B y :=
  fun _ ⟨a,m,e⟩ => ⟨a,l m,e⟩
lemma sweep_go (m : g ∈ A) (h : z ∈ sweep A y) : g • z ∈ sweep A y := by
  obtain ⟨k,n,rfl⟩ := h
  exact ⟨g*k,mul_mem m n,mul_smul _ _ _⟩
lemma sweep_back (m : g ∈ A) (h : z ∈ sweep A y) : g⁻¹ • z ∈ sweep A y :=
  sweep_go (inv_mem m) h
lemma sweep_between (p : x ∈ sweep A y) (q : z ∈ sweep A y) : ∃ a ∈ A, a • x = z := by
  obtain ⟨b,h,rfl⟩ := p
  obtain ⟨a,k,rfl⟩ := q
  exact ⟨a*b⁻¹,mul_mem k (inv_mem h),by rw [mul_smul,inv_smul_smul]⟩

lemma sweep_trans {Γ : SimpleGraph V} (h : Γ.neighborSet x ⊆ sweep A y) (k : A ≤ stabilizer G x) :
    StarTransitiveAt Γ A x := by
  intro u v m n
  obtain ⟨a,b,t⟩ := sweep_between (h m) (h n)
  exact ⟨a,b,mem_stabilizer_iff.mp (k b),t⟩

lemma decompose (m : g • y ∈ sweep A y) : ∃ b ∈ A, (b⁻¹*g) • y = y := by
  obtain ⟨b,u,p⟩ := m
  exact ⟨b,u,by rw [mul_smul,← p,inv_smul_smul]⟩

lemma sweep_le (k : A ≤ X) (l : X ⊓ stabilizer G y ≤ B) (p : B ≤ X)
    (h : sweep A y ⊆ sweep B y) : A ≤ B := by
  intro g m
  obtain ⟨b,u,r⟩ := decompose (h ⟨g,m,rfl⟩)
  simpa using B.mul_mem u (l ⟨X.mul_mem (X.inv_mem (p u)) (k m),mem_stabilizer_iff.mpr r⟩)

def Changes (g : G) (Y : Set V) :=
  (∃ z ∈ Y, g • z = z) ∧ ∃ v ∈ Y, g • v ≠ v

structure StarPair (X C : Subgroup G) (y : V) : Prop where
  normal : Inside X C
  full : sweep X y ⊆ sweep C y
  force : ∀ B ≤ C, X ≤ normalizer (B : Set G) → ∀ g ∈ B, Changes g (sweep X y) →
    sweep X y ⊆ sweep B y

namespace Series
variable {d h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

variable {a : LC S.Bar} {C X : Subgroup S.H} {g : S.H}
abbrev pin (a : LC S.Bar) (x y : Node d) := S.baseFix a x ⊓ S.K y
abbrev arm (a : LC S.Bar) (x y : Node d) := S.branch a x ⊓ S.K y

structure Pick (a : LC S.Bar) (x y : Node d) (C : Subgroup S.H) : Prop where
  low : S.arm a x y ≤ C
  high : C ≤ S.branch a x
  norm : S.pin a x y ≤ normalizer (C : Set S.H)
  wide : StarTransitiveAt (tree d) (S.branch aᶜ x ⊔ C) x

structure Chosen (a : LC S.Bar) (x y : Node d) (C : Subgroup S.H)  : Prop extends S.Pick a x y C where
  least : ∀ B ≤ C, S.Pick a x y B → C ≤ B

lemma in_star (e : (tree d).Adj x y) (l : C ≤ S.K x) :
    sweep C y ⊆ (tree d).neighborSet x := by
  rintro _ ⟨g,h,rfl⟩
  exact S.adj_move (l h) e

lemma choose_part (m : S.Atom a) (e : (tree d).Adj x y) :
    ∃ C, S.Chosen a x y C := by
  let T := {Z | ∃ C, S.Pick a x y C ∧ sweep C y = Z}
  have f : T.Finite := (S.star_finite x).powerset.subset (by
    rintro _ ⟨C,p,rfl⟩
    exact S.in_star e (p.high.trans inf_le_right))
  have p : S.Pick a x y (S.branch a x) :=
    ⟨inf_le_left,le_rfl,inf_le_left.trans (S.branch_norm _ _),S.both_star m e⟩
  obtain ⟨_,⟨C,q,rfl⟩,minimal⟩ := f.exists_minimal ⟨_,_,p,rfl⟩
  refine ⟨C,q,fun B l b => sweep_le q.high b.low b.high ?_⟩
  exact minimal ⟨B,b,rfl⟩ (sweep_mono l y)

abbrev piece (a : LC S.Bar) (x y : Node d) (C : Subgroup S.H) := C ⊔ S.pin a x y

namespace Chosen
variable {S}
lemma up (p : S.Chosen a x y C) : S.piece a x y C ≤ S.baseFix a x :=
  sup_le (p.high.trans (S.branch_base _ _)) inf_le_left

lemma split (p : S.Chosen a x y C) (m : g ∈ S.piece a x y C) :
    ∃ b ∈ C, ∃ t ∈ S.pin a x y, b*t = g := factor_left p.norm m

lemma full (p : S.Chosen a x y C) : sweep (S.piece a x y C) y ⊆ sweep C y := by
  rintro _ ⟨g,m,rfl⟩
  obtain ⟨b,k,t,h,rfl⟩ := p.split m
  exact ⟨b,k,by rw [mul_smul,mem_stabilizer_iff.mp h.2]⟩

lemma cover (p : S.Chosen a x y C) (e : (tree d).Adj x y) (f : (tree d).Adj x z) :
    ∃ q ∈ S.branch aᶜ x, ∃ k ∈ C, q • (k • y) = z := by
  obtain ⟨b,m,_,rfl⟩ := p.wide y z e f
  obtain ⟨q,mq,k,n,rfl⟩ := factor_left (p.high.trans ((S.branch_base _ _).trans (S.other_norm _ _))) m
  exact ⟨q,mq,k,n,(mul_smul _ _ _).symm⟩

lemma sizes (p : S.Chosen a x y C) (m : S.Atom a) (e : (tree d).Adj x y) :
    1 < (sweep (S.piece a x y C) y).ncard ∧ (sweep (S.piece a x y C) y).ncard < d := by
  let X := S.piece a x y C
  have l := S.in_star e (p.up.trans inf_le_right)
  have f := (S.star_finite x).subset l
  constructor
  · rw [Set.one_lt_ncard f]
    by_contra! h
    apply S.omit_star e m.1
    apply sweep_trans _ inf_le_right (y := y)
    intro z hz
    obtain ⟨q,mq,b,mb,rfl⟩ := p.cover e hz
    rw [← h y (sweep_self _ _) _ (show b • y ∈ sweep X y from ⟨b,mem_sup_left mb,rfl⟩)]
    exact ⟨q,mq,rfl⟩
  have c : ((tree d).neighborSet x).ncard = d := by
    obtain ⟨g,rfl⟩ := S.everywhere (root d) x
    let j : (tree d).neighborSet (g • root d) ≃ (tree d).neighborSet (root d) :=
      ⟨fun z => ⟨g⁻¹ • z.val,(S.H_act g _ _).mpr (by rw [smul_inv_smul];exact z.property)⟩,
       fun z => ⟨g • z.val,(S.H_act g _ _).mp z.property⟩,
       fun _ => Subtype.ext (smul_inv_smul _ _),fun _ => Subtype.ext (inv_smul_smul _ _)⟩
    exact (Nat.card_congr (j.trans S.label)).trans (Nat.card_fin d)
  apply lt_of_lt_of_eq _ c
  apply Set.ncard_lt_ncard _ (S.star_finite x)
  refine ⟨l,fun h => ?_⟩
  have n : aᶜ ≠ ⊥ := by simpa using m.2.1
  apply S.omit_star e n
  rw [compl_compl]
  exact sweep_trans (h.trans (p.full.trans (sweep_mono p.high y))) inf_le_right
end Chosen
end Series

end
end PSV
