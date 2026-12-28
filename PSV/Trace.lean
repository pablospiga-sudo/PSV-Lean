module

public import PSV.MapsAtEdge

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

variable {G : Type u} [Group G] {D : Type w} [Group D] {X : Subgroup G} {f : X →* D}
    {a b : G} {l m : D}

lemma traceMap.mul (p : traceMap f a l) (q : traceMap f b m) : traceMap f (a*b) (l*m) := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  exact ⟨mul_mem i j,map_mul f ⟨a,i⟩ ⟨b,j⟩⟩

lemma traceMap.inv (p : traceMap f a l) : traceMap f a⁻¹ l⁻¹ := by
  obtain ⟨i,rfl⟩ := p
  exact ⟨inv_mem i,map_inv f ⟨a,i⟩⟩

lemma traceMap.only (p : traceMap f a l) (q : traceMap f a m) : l = m :=
  p.choose_spec.symm.trans q.choose_spec

lemma traceMap.adjust (p : traceMap f a l) (q : traceMap f (a⁻¹*b) 1) : traceMap f b l := by
  simpa using p.mul q

lemma star_subset {d : ℕ} {x y : Node d} (e : (tree d).Adj x y) :
    stars x y ⊆ Series.disk x 2 := by
  rintro z (h|h)
  · exact Nat.le_trans h (by decide : 1 ≤ 2)
  exact (regular_tree d).connected.dist_triangle.trans
    (Nat.add_le_add (dist_eq_one_iff_adj.mpr e).le h)

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

lemma approximate (g : S.H) : ∃ f : S.Seq, ∀ z, S.Moves f z (g • z) := by
  obtain ⟨⟨a,b⟩,⟨k,r,_⟩,h⟩ := g.property
  change a = g.val at h
  subst a
  exact ⟨k,r.1⟩

def approx (g : S.H) := (S.approximate g).choose

lemma approximates (g : S.H) (z : Node d) : ∀ᶠ i in along, S.approx g i • z = g • z :=
  (S.approximate g).choose_spec z

lemma on_finite (g : S.H) {Y : Set (Node d)} (f : Y.Finite) :
    ∀ᶠ i in along, agreesOn Y (S.approx g i) g :=
  (eventually_all_finite f).mpr fun z _ => S.approximates g z

lemma back_finite (x y : Node d) {Y : Set (Node d)} (f : Y.Finite) :
    ∀ᶠ i in along, ∀ g : (S.term i).G, g • x = y → ∃ k : S.H, agreesOn Y g k := by
  by_contra e
  have h := une.mpr e
  simp only [not_forall] at h
  obtain ⟨g,m⟩ := uchoose h
  obtain ⟨a,r⟩ := S.realize (g := g) (x := x) (y := y) (m.mono fun _ k => k.1)
  have w : ∀ᶠ i in along, ∀ z ∈ Y, g i • z = a.1 z := (eventually_all_finite f).mpr fun z _ => r.1 z
  obtain ⟨i,l,j⟩ := (m.and w).exists
  exact l.2 ⟨⟨a.1,a,S.all_mem r,rfl⟩,j⟩

lemma forward_ball (x : Node d) (t : ℕ) :
    ∀ᶠ i in along, ∀ k ∈ S.K x, ∃ g : (S.term i).G, agreesOn (disk x t) g k := by
  let _ := (S.disk_fin x t).to_subtype
  let f (k : S.K x) : disk x t → disk x t := fun z => ⟨k.val • z.val,by
    change (tree d).dist x (k.val • z.val) ≤ t
    have e : (tree d).dist (k.val • x) (k.val • z.val) ≤ t := (S.tree_distance _ k.val _).le.trans z.property
    rwa [mem_stabilizer_iff.mp k.property] at e⟩
  suffices v : ∀ᶠ i in along, ∀ b ∈ Set.range f, ∃ g : (S.term i).G, ∀ z : disk x t, g • z.val = (b z).val by
    refine v.mono fun i h k m => ?_
    obtain ⟨g,l⟩ := h _ ⟨⟨k,m⟩,rfl⟩
    exact ⟨g,fun z hz => l ⟨z,hz⟩⟩
  apply (eventually_all_finite (Set.toFinite (Set.range f))).mpr
  rintro _ ⟨k,rfl⟩
  exact (S.on_finite k.val (S.disk_fin x t)).mono fun i h => ⟨_,fun z => h z.val z.property⟩

lemma move_disk {g : S.H} (h : g • x = y) {t : ℕ} (u : z ∈ disk x t) : g • z ∈ disk y t := by
  subst y
  exact (S.tree_distance _ _ _).le.trans u

lemma perm_stars {g : S.H} {a : LC S.Bar} (h : g ∈ S.door a x y) (u : z ∈ stars x y) :
    g • z ∈ stars x y := by
  rcases h.2 with ⟨p,q⟩|⟨p,q⟩
  · exact Or.imp (S.move_disk p) (S.move_disk q) u
  exact (Or.imp (S.move_disk p) (S.move_disk q) u).symm

variable {D : Type} [Group D] {X : Subgroup S.H} {v : X →* D}
def induced (i : ℕ) (v : X →* D) (o : Node d) (k : X ≤ S.K o) : Subgroup ((S.term i).G × D) where
  carrier := {g | ∃ b : S.H, traceMap v b g.2 ∧ agreesOn (disk o 2) g.1 b}
  one_mem' := ⟨1,⟨one_mem _,map_one v⟩,fun _ _ => (one_smul _ _).trans (one_smul _ _).symm⟩
  mul_mem' := by
    rintro g h ⟨a,u,w⟩ ⟨b,t,j⟩
    refine ⟨a*b,u.mul t,?_⟩
    intro z l
    rw [Prod.fst_mul,mul_smul,j _ l,w _ (S.move_disk (mem_stabilizer_iff.mp (k t.choose)) l),mul_smul]
  inv_mem' := by
    rintro g ⟨a,u,w⟩
    refine ⟨a⁻¹,u.inv,?_⟩
    intro z l
    rw [Prod.fst_inv,inv_smul_eq_iff,w _ (S.move_disk (mem_stabilizer_iff.mp (k (inv_mem u.choose))) l),
      smul_inv_smul]

lemma induced_mem {i : ℕ} {k : X ≤ S.K x} {g : (S.term i).G × D} :
    g ∈ S.induced i v x k ↔ ∃ b : S.H, traceMap v b g.2 ∧ agreesOn (disk x 2) g.1 b := Iff.rfl
end Series

end
end PSV
