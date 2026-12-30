module

public import PSV.Graph

/-!
The local condition (1.1) of the revised paper. Only the full group is
assumed transitive. In particular (L,1) occurs in Section 6, Case 2.
-/
@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z

variable {Ω : Type u} {L D : Subgroup (Equiv.Perm Ω)}

def Weak (L D : Subgroup (Equiv.Perm Ω)) : Prop :=
  D ≤ L ∧ Normalizes L D ∧ Transitive L ∧
  ∀ N ≤ D, Normalizes L N → Transitive N ∨ Semiregular N

theorem weak_self : Weak L L ↔ Semiprimitive L := by
  constructor
  · exact fun h => h.2.2
  exact fun h => ⟨le_rfl,fun _ m _ b => L.mul_mem (L.mul_mem m b) (L.inv_mem m),h⟩

theorem weak_bot : Weak L ⊥ ↔ Transitive L := by
  constructor
  · exact fun h => h.2.2.1
  intro t
  refine ⟨bot_le,?_,t,fun _ u _ => .inr (fun _ m _ _ => mem_bot.mp (u m))⟩
  intro g _ b hb
  simp [mem_bot.mp hb]

theorem weak_of_relative (r : Relative L D) : Weak L D := by
  refine ⟨r.1,r.2.1,?_,r.2.2.2⟩
  intro x y
  obtain ⟨g,m,e⟩ := r.2.2.1 x y
  exact ⟨g,r.1 m,e⟩

theorem relative_iff : Relative L D ↔ Weak L D ∧ Transitive D :=
  ⟨fun r => ⟨weak_of_relative r,r.2.2.1⟩,fun ⟨w,t⟩ => ⟨w.1,w.2.1,t,w.2.2.2⟩⟩

theorem fixer (s : D ≤ L) (n : Normalizes L D) (t : Transitive L) :
    Weak L D ↔ ∀ a ∈ D, a ≠ 1 → ∀ x : Ω, a x = x → Transitive (conjugateSpan L a) := by
  constructor
  · intro r a ha ne x hx
    rcases r.2.2.2 _ (conjugateSpan_le n ha) (normalizes_conjugateSpan L a) with h | h
    · exact h
    exact (ne (h a (mem_conjugateSpan L a) x hx)).elim
  intro h
  refine ⟨s,n,t,?_⟩
  intro N u m
  by_cases k : Transitive N
  · exact .inl k
  right
  intro g mg x ex
  by_contra ng
  apply k
  intro i j
  obtain ⟨b,hb,e⟩ := h g (u mg) ng x ex i j
  exact ⟨b,conjugateSpan_le m mg hb,e⟩

theorem Weak.dichotomy (r : Weak L D) : Relative L D ∨ Semiregular D :=
  (r.2.2.2 D le_rfl r.2.1).imp (fun t => relative_iff.mpr ⟨r,t⟩) id

theorem Weak.restrict {N : Subgroup (Equiv.Perm Ω)} (r : Weak L D)
    (u : N ≤ D) (m : Normalizes L N) : Weak L N :=
  ⟨u.trans r.1,m,r.2.2.1,fun K s => r.2.2.2 K (s.trans u)⟩

variable {V : Type u} {G : Type v} [Group G] [MulAction G V] {Γ : SimpleGraph V}
  {x y : V} {d : ℕ} {p : Preserves Γ G} {A : Subgroup G}

def At (p : Preserves Γ G) (A : Subgroup G) (x : V) (d : ℕ) : Prop :=
  ∃ e : Γ.neighborSet x ≃ Fin d,
    Weak (starHom p x e).range ((A.subgroupOf (stabilizer G x)).map (starHom p x e))

theorem at_top : At p ⊤ x d ↔
    ∃ e : Γ.neighborSet x ≃ Fin d, Semiprimitive (starHom p x e).range := by
  simp only [At,top_subgroupOf,Subgroup.map_top,weak_self]

theorem At.star (r : At p A x d) : StarTransitiveAt Γ (⊤ : Subgroup G) x := by
  intro y z hy hz
  obtain ⟨e,h⟩ := r
  obtain ⟨_,⟨a,rfl⟩,eq⟩ := h.2.2.1 (e ⟨y,hy⟩) (e ⟨z,hz⟩)
  rw [starHom_apply] at eq
  exact ⟨a.val,trivial,mem_stabilizer_iff.mp a.property,congrArg Subtype.val (e.injective eq)⟩

theorem At.neighbour (r : At p A x d) (e : Γ.Adj x y) : 0 < d := by
  obtain ⟨l,_⟩ := r
  exact lt_of_le_of_lt (Nat.zero_le _) (l ⟨y,e⟩).isLt

end GS
