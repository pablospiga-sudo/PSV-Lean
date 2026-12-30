module
public import GS.Bipartite

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
open PSV.Converse
namespace Amalgam
variable {a b : ℕ} {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))}
variable {X Y G : Type} [Group X] [Group Y] [Group G]
variable (P : Labelling X L) (Q : Labelling Y M) (σ : P.edge ≃* Q.edge)

section
variable {V : Type} [MulAction G V] {Γ : SimpleGraph V} (p : Preserves Γ G)
    (x y : V) (f : X →* G)
    (hf : ∀ g, g • x = x ↔ g ∈ f.range)
    (ht : ∀ a, f a • y = y ↔ a ∈ P.edge)
    (ne : ∀ z, Γ.Adj x z ↔ ∃ a : X, f a • y = z)
include hf ht ne in
lemma local_image : ∃ i : Γ.neighborSet x ≃ Fin a, (starHom p x i).range = L := by
  have same (u v : X) : f u • y = f v • y ↔ P.point u = P.point v := by
    rw [P.equal_point,← ht,map_mul,map_inv,mul_smul,inv_smul_eq_iff]
  let F (i : Fin a) : Γ.neighborSet x := ⟨f (rep P i) • y,(ne _).mpr ⟨_,rfl⟩⟩
  have h (u : X) : (F (P.point u)).val = f u • y := (same _ _).mpr (rep_point P _)
  have bij : Function.Bijective F := by
    constructor
    · intro i j e
      have t := (same (rep P i) (rep P j)).mp (congrArg Subtype.val e)
      rwa [rep_point,rep_point] at t
    rintro ⟨z,m⟩
    obtain ⟨u,rfl⟩ := (ne z).mp m
    exact ⟨_,Subtype.ext (h u)⟩
  let I := (Equiv.ofBijective F bij).symm
  have eq (g : stabilizer G x) (u : X) (e : g.val = f u) :
      starHom p x I g = (P.proj u).val := by
    apply Equiv.Perm.ext
    intro i
    obtain ⟨v,rfl⟩ := P.points i
    have t := starHom_apply p x I g (I.symm (P.point v))
    rw [Equiv.apply_symm_apply] at t
    rw [t,← Equiv.eq_symm_apply]
    apply Subtype.ext
    change g.val • (F (P.point v)).val = (F (P.proj u • P.point v)).val
    rw [← P.point_mul,h,h,e,map_mul,mul_smul]
  refine ⟨I,le_antisymm ?_ ?_⟩
  · rintro _ ⟨g,rfl⟩
    obtain ⟨u,e⟩ := (hf _).mp (mem_stabilizer_iff.mp g.property)
    rw [eq g u e.symm]
    exact (P.proj u).property
  intro k m
  obtain ⟨u,e⟩ := P.onto ⟨k,m⟩
  let g : stabilizer G x := ⟨f u,mem_stabilizer_iff.mpr ((hf _).mpr ⟨u,rfl⟩)⟩
  exact ⟨g,(eq g u rfl).trans (congrArg Subtype.val e)⟩
end

def Witness (L : Subgroup (Equiv.Perm (Fin a))) (M : Subgroup (Equiv.Perm (Fin b))) (n : ℕ) :=
  ∃ (V G : Type) (_ : Finite V) (_ : Finite G) (_ : Group G)
    (_ : MulAction G V) (_ : FaithfulSMul G V)
    (Γ : SimpleGraph V) (_ : Γ.Connected) (p : Preserves Γ G) (x y : V) (_ : Γ.Adj x y)
    (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
    (starHom p x i).range = L ∧ (starHom p y j).range = M ∧ Nat.card (GS.edge G x y) = n

theorem realise [Finite X] [Finite Y] (rig : Faithful P Q σ) : Witness L M (Nat.card P.edge) := by
  let D := complete P Q σ
  have l (z : D.Nodes) : D.graph.Adj D.x z ↔ ∃ u, D.left u • D.y = z := by
    constructor
    · rintro (⟨g,h,rfl⟩|⟨g,rfl,h⟩)
      · obtain ⟨u,rfl⟩ := (D.fixX _).mp h
        exact ⟨u,rfl⟩
      exact False.elim (D.separate g⁻¹ (by rw [← h,inv_smul_smul]))
    rintro ⟨u,rfl⟩
    exact .inl ⟨_,(D.fixX _).mpr ⟨u,rfl⟩,rfl⟩
  have r (z : D.Nodes) : D.graph.Adj D.y z ↔ ∃ v, D.right v • D.x = z := by
    constructor
    · rintro (⟨g,h,rfl⟩|⟨g,rfl,h⟩)
      · exact False.elim (D.separate g h)
      obtain ⟨v,rfl⟩ := (D.fixY _).mp h
      exact ⟨v,rfl⟩
    rintro ⟨v,rfl⟩
    exact .inr ⟨_,rfl,(D.fixY _).mpr ⟨v,rfl⟩⟩
  obtain ⟨i,u⟩ := local_image P D.action D.x D.y D.left D.fixX D.tipX l
  obtain ⟨j,v⟩ := local_image Q D.action D.y D.x D.right D.fixY D.tipY r
  exact ⟨D.Nodes,generated P Q σ,inferInstance,inferInstance,inferInstance,inferInstance,
    D.faithful rig,D.graph,D.connected,D.action,D.x,D.y,D.base,i,j,u,v,D.arc_order⟩

def Restrictive (L : Subgroup (Equiv.Perm (Fin a))) (M : Subgroup (Equiv.Perm (Fin b))) :=
  ∃ c : ℕ, ∀ n : ℕ, Witness L M n → n ≤ c

theorem bounded {c : ℕ}
    (k : ∀ (V G : Type) [Group G] [MulAction G V] [FaithfulSMul G V]
      (Γ : SimpleGraph V), Γ.Connected → (∀ z : V, Finite (stabilizer G z)) →
      ∀ (p : Preserves Γ G) (x y : V), Γ.Adj x y →
      ∀ (i : Γ.neighborSet x ≃ Fin a) (j : Γ.neighborSet y ≃ Fin b),
      Semiprimitive (starHom p x i).range → Semiprimitive (starHom p y j).range →
      Estimates G x y a b c)
    (s : Semiprimitive L) (t : Semiprimitive M) (n) (w : Witness L M n) : n ≤ c := by
  obtain ⟨V,G,_,_,_,_,_,Γ,conn,p,x,y,e,i,j,r,u,h⟩ := w
  rw [← h]
  exact (k V G Γ conn (fun _ => inferInstance) p x y e i j (r ▸ s) (u ▸ t)).1

theorem sufficient (ha : 0 < a) (hb : 0 < b) (s : Semiprimitive L) (t : Semiprimitive M) :
    Restrictive L M := by
  obtain ⟨c,_,k⟩ := semiprimitive.{0,0} a b ha hb
  exact ⟨c,bounded k s t⟩

theorem amalgams (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℕ, 0 < c ∧ ∀ {L : Subgroup (Equiv.Perm (Fin a))} {M : Subgroup (Equiv.Perm (Fin b))},
      Semiprimitive L → Semiprimitive M →
      ∀ {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
      (P : Labelling X L) (Q : Labelling Y M) (σ : P.edge ≃* Q.edge),
      Faithful P Q σ → Nat.card P.edge ≤ c := by
  obtain ⟨c,h,k⟩ := semiprimitive.{0,0} a b ha hb
  exact ⟨c,h,fun s t _ _ _ _ _ _ P Q σ f => bounded k s t _ (realise P Q σ f)⟩

end Amalgam
end
end GS
