module

public import PSV.Up
public import PSV.Family

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup
open scoped Pointwise
set_option maxHeartbeats 1400000
universe u v w z
variable {d : ℕ} {V : Type u} {Γ : SimpleGraph V} {G : Type v} [Group G] [MulAction G V]
variable {A : Subgroup G} {π : Node d → V}

namespace Covers
variable (C : Covers (tree d) Γ π) (D : Data Γ A d)
include C D

omit D in
lemma dist_le (x y : Node d) : Γ.dist (π x) (π y) ≤ (tree d).dist x y := by
  obtain ⟨p,hp⟩ := (regular_tree d).connected.exists_walk_length_eq_dist x y
  let f : tree d →g Γ := ⟨π,fun e => C.send e⟩
  have b := SimpleGraph.dist_le (p.map f)
  rw [Walk.length_map,hp] at b
  exact b

theorem ball_image (x : Node d) (u : V) :
    ∃ y, π y = u ∧ (tree d).dist x y = Γ.dist (π x) u := by
  generalize he : Γ.dist (π x) u = n
  induction n generalizing u with
  | zero =>
    exact ⟨x,D.conn.dist_eq_zero_iff.mp he,by simp⟩
  | succ n ih =>
    obtain ⟨w,e,s⟩ := D.pre (show π x ≠ u by intro t; simp [t] at he)
    obtain ⟨v,hv,tv⟩ := ih w (by omega)
    obtain ⟨y,ey,hy⟩ := C.back (show Γ.Adj (π v) u by rw [hv]; exact e.symm)
    have a := C.dist_le x y
    rw [hy,he] at a
    refine ⟨y,hy,le_antisymm ?_ a⟩
    exact (regular_tree d).connected.dist_triangle.trans
      ((congrArg₂ Nat.add tv (dist_eq_one_iff_adj.mpr ey)).le)

theorem ball_iff (x : Node d) (i : ℕ) {g : lifts G π} (gx : g • x = x) :
    g ∈ ballKernel (tree d) (upstairs A π) x i ↔ down G π g ∈ ballKernel Γ A (π x) i := by
  rw [in_ball,in_ball]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro b u h
    obtain ⟨y,rfl,t⟩ := C.ball_image D x u
    rw [← downstairs g y,b _ (t.le.trans h)]
  intro b y h
  generalize he : (tree d).dist x y = n at *
  induction n generalizing y with
  | zero => rw [← (regular_tree d).connected.dist_eq_zero_iff.mp he]; exact gx
  | succ n ih =>
    obtain ⟨v,e,t⟩ := (C.data D).pre (show x ≠ y by intro k; simp [k] at he)
    have z := ih v (by omega) (by omega)
    have m := (up_act G π g _ _).mp e.symm
    rw [z] at m
    exact C.unique m e.symm ((downstairs g y).trans
      (b _ ((C.dist_le x y).trans (he.le.trans h))))

noncomputable def ballIso (C : Covers (tree d) Γ π) (D : Data Γ A d) (x : Node d) (i : ℕ) :
    ballKernel (tree d) (upstairs A π) x i ≃* ballKernel Γ A (π x) i :=
  MulEquiv.ofBijective
    ({ toFun := fun a => ⟨down G π a.val,
         (C.ball_iff D x i (mem_stabilizer_iff.mp (ball_stab a.property))).mp a.property⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl } :
       ballKernel (tree d) (upstairs A π) x i →* ballKernel Γ A (π x) i)
    ⟨fun a b e => Subtype.ext (C.down_inj (mem_stabilizer_iff.mp (ball_stab a.property))
      (mem_stabilizer_iff.mp (ball_stab b.property)) (congrArg Subtype.val e)),
      fun a => by
        obtain ⟨g,t,h⟩ := C.lift_to D.act a.val (mem_stabilizer_iff.mp (ball_stab a.property)).symm
        exact ⟨⟨g,(C.ball_iff D x i h).mpr (t.symm ▸ a.property)⟩,Subtype.ext t⟩⟩

theorem dd_bot {x y : Node d} (e : (tree d).Adj x y) {i : ℕ} (hi : 1 ≤ i) :
    DD (tree d) (upstairs A π) x y i = ⊥ ↔ DD Γ A (π x) (π y) i = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall,Subgroup.eq_bot_iff_forall]
  constructor
  · intro h a m
    obtain ⟨g,t,hx⟩ := C.lift_to D.act a (mem_stabilizer_iff.mp (ball_stab m.1)).symm
    have b := (C.ball_iff D x i hx).mpr (show down G π g ∈ _ by rw [t]; exact m.1)
    have hy := (in_ball.mp b).2 y ((dist_eq_one_iff_adj.mpr e).le.trans hi)
    have k := h g ⟨b,(C.ball_iff D y i hy).mpr (by rw [t]; exact m.2)⟩
    rw [← t,k,map_one]
  intro h g m
  have gx := mem_stabilizer_iff.mp (ball_stab m.1)
  have gy := mem_stabilizer_iff.mp (ball_stab m.2)
  exact C.down_inj gx (one_smul _ _) ((h _ ⟨(C.ball_iff D x i gx).mp m.1,
    (C.ball_iff D y i gy).mp m.2⟩).trans (map_one _).symm)

theorem last {r : ℕ} (hr : 1 ≤ r) (L : Last Γ A r) :
    Last (tree d) (upstairs A π) r := by
  obtain ⟨a,b,e⟩ := L.edge
  obtain ⟨x,rfl⟩ := C.onto D.conn (root d) a
  obtain ⟨y,k,_⟩ := C.back e
  exact ⟨⟨x,y,k⟩,fun f => mt (C.dd_bot D f hr).mp (L.live (C.send f)),
    fun f => (C.dd_bot D f (by omega)).mpr (L.dead (C.send f))⟩

theorem prime {p : ℕ} (P : EdgeP Γ A p) : EdgeP (tree d) (upstairs A π) p := by
  intro x y e
  let f : DD (tree d) (upstairs A π) x y 1 →* DD Γ A (π x) (π y) 1 :=
    { toFun := fun a => ⟨down G π a.val,
        (C.ball_iff D x 1 (mem_stabilizer_iff.mp (ball_stab a.property.1))).mp a.property.1,
        (C.ball_iff D y 1 (mem_stabilizer_iff.mp (ball_stab a.property.2))).mp a.property.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact (P (C.send e)).of_injective f (fun a b eq => Subtype.ext (C.down_inj
    (mem_stabilizer_iff.mp (ball_stab a.property.1))
    (mem_stabilizer_iff.mp (ball_stab b.property.1)) (congrArg Subtype.val eq)))

noncomputable def smallerIso (C : Covers (tree d) Γ π) (D : Data Γ A d) (x : Node d) :
    ↥(upstairs A π ⊓ stabilizer (lifts G π) x) ≃* ↥(A ⊓ stabilizer G (π x)) := by
  rw [← (C.data D).zero_ball,← D.zero_ball]
  exact C.ballIso D x 0

end Covers
end PSV
