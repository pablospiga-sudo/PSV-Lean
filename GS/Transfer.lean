module
public import GS.Routes

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section

@[instance_reducible] def firstAction (G : Type u) (D : Type w) (V : Type v)
    [Group G] [Group D] [MulAction G V] : MulAction (G × D) V :=
  MulAction.compHom V (MonoidHom.fst G D)
namespace Series
variable {d : Degrees} {h n i j t : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}
variable {a : LC S.Bar} {C X Y T Z : Subgroup S.H} {g : S.H}

variable {D : Type} [Group D] {v : X →* D} {q : Y →* D}
local instance act (n : ℕ) : MulAction ((S.term n).G × D) (Node d) :=
  firstAction _ _ _
lemma induced_fix (i : ℕ) (k : X ≤ S.K x) :
    S.induced i v x k ≤ stabilizer ((S.term i).G × D) x := by
  intro g h
  obtain ⟨b,t,l⟩ := S.induced_mem.mp h
  exact mem_stabilizer_iff.mpr ((l x (by simp [disk])).trans (mem_stabilizer_iff.mp (k t.choose)))

lemma induced_finite (i : ℕ) (k : X ≤ S.K x) [Finite D] :
    Finite (S.induced i v x k) := by
  let _ := (S.term i).D.fin x
  let f (g : S.induced i v x k) : stabilizer (S.term i).G x × D :=
    (⟨g.val.1,mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp (S.induced_fix i k g.property))⟩,g.val.2)
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (Prod.ext
    (congrArg (fun z => z.1.val) h) (congrArg (fun z : stabilizer (S.term i).G x × D => z.2) h)))

lemma transfer_across (kx : X ≤ S.K x) (ky : Y ≤ S.K y)
    (agr : ∀ g : S.H, g • x = x → g • y = y → ∀ u, traceMap v g u → traceMap q g u)
    (van : ∀ g, (∀ z ∈ disk x 3, g • z = z) → traceMap v g 1) :
    ∀ᶠ i in along, ∀ b ∈ S.induced i v x kx, b • y = y → b ∈ S.induced i q y ky := by
  filter_upwards [S.back_finite x x ((S.disk_fin x 3).union (S.disk_fin y 3))] with i h
  intro b m f
  have bx : b.1 • x = x := mem_stabilizer_iff.mp (S.induced_fix i kx m)
  obtain ⟨g,l⟩ := h _ bx
  have gx := (l x (Or.inl (by simp [disk]))).symm.trans bx
  have gy := (l y (Or.inr (by simp [disk]))).symm.trans (show b.1 • y = y from f)
  obtain ⟨a,t,u⟩ := S.induced_mem.mp m
  have z := t.adjust (van (a⁻¹*g) (by
    intro w r
    rw [mul_smul,← l _ (.inl r),u _ r,inv_smul_smul]))
  exact S.induced_mem.mpr ⟨g,agr _ gx gy _ z,fun _ r => l _ (.inr r)⟩

lemma transfer_edge (e : (tree d).Adj x y) (kx : X ≤ S.K x) (ky : Y ≤ S.K y)
    (r : S.Matched x y X Y v q) :
    ∀ᶠ i in along, Joined (S.induced i v x kx) (S.induced i q y ky) x y := by
  filter_upwards [S.transfer_across kx ky (fun g a b u => (r.agree g a b u).mp) r.deepX,
    S.transfer_across ky kx (fun g b a u => (r.agree g a b u).mpr) r.deepY] with i p q
  exact ⟨fun g => (S.term i).D.act g.1,e,S.induced_fix i kx,S.induced_fix i ky,p,q⟩

lemma Selected.same_pair {S : Series.{v} d h c} {X C : Subgroup S.H} {v : X →* D}
    (p : S.Selected x y X C v) (e : (tree d).Adj x y) :
    ∀ᶠ i in along, SameOn (sweep X y) X (S.induced i v x p.fix) ∧
      SameOn (sweep X y) C (S.induced i v x p.fix ⊓ (MonoidHom.snd _ D).ker) := by
  have l : sweep X y ⊆ disk x 3 := fun _ h => (dist_eq_one_iff_adj.mpr (S.in_star e p.fix h)).le.trans
    (by decide : 1 ≤ 3)
  filter_upwards [S.forward_ball x 3] with i w
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro g h
    obtain ⟨b,k⟩ := w _ (p.fix h)
    exact ⟨(b,v ⟨g,h⟩),S.induced_mem.mpr ⟨g,⟨h,rfl⟩,k⟩,fun z j => (k _ (l j)).symm⟩
  · intro g h
    obtain ⟨b,k,n⟩ := S.induced_mem.mp h
    exact ⟨b,k.choose,fun _ j => n _ (l j)⟩
  · intro g h
    obtain ⟨b,k⟩ := w _ (p.fix (p.sub h))
    exact ⟨(b,1),⟨S.induced_mem.mpr ⟨g,p.kill g h,k⟩,rfl⟩,fun _ j => (k _ (l j)).symm⟩
  intro g h
  obtain ⟨b,k,n⟩ := S.induced_mem.mp h.1
  rw [show g.2 = 1 from h.2] at k
  obtain ⟨u,m,t⟩ := p.small _ k
  exact ⟨u,m,fun _ j => (n _ (l j)).trans (t _ j)⟩


lemma approximated_orbit (v : X →* D) (q : Y →* D) (k : X ≤ S.K x) (l : Y ≤ S.K y)
    (h : z ∈ sweep (X ⊔ Y) u) :
    ∀ᶠ i in along, z ∈ sweep (S.induced i v x k ⊔ S.induced i q y l) u := by
  obtain ⟨g,m,rfl⟩ := h
  let E (i) := S.induced i v x k ⊔ S.induced i q y l
  have w : ∃ f : S.Seq, (∀ a, S.Moves f a (g • a)) ∧ ∀ᶠ i in along, ∃ d, (f i,d) ∈ E i := by
    rw [sup_eq_closure] at m
    induction m using Subgroup.closure_induction with
    | mem g h =>
      rcases h with h|h
      · exact ⟨S.approx g,S.approximates g,(S.on_finite g (S.disk_fin x 3)).mono
          fun i l => ⟨v ⟨g,h⟩,mem_sup_left (S.induced_mem.mpr ⟨g,⟨h,rfl⟩,l⟩)⟩⟩
      exact ⟨S.approx g,S.approximates g,(S.on_finite g (S.disk_fin y 3)).mono
        fun i l => ⟨q ⟨g,h⟩,mem_sup_right (S.induced_mem.mpr ⟨g,⟨h,rfl⟩,l⟩)⟩⟩
    | one => exact ⟨1,by simpa using S.mv_one,Eventually.of_forall fun _ => ⟨1,one_mem _⟩⟩
    | mul a b _ _ h j =>
      obtain ⟨f,l,u⟩ := h
      obtain ⟨g,m,w⟩ := j
      refine ⟨f*g,fun z => by rw [mul_smul];exact S.mv_mul (l _) (m _),?_⟩
      filter_upwards [u,w] with i ⟨t,c⟩ ⟨v,n⟩
      exact ⟨t*v,(E i).mul_mem c n⟩
    | inv a _ j =>
      obtain ⟨f,l,u⟩ := j
      refine ⟨f⁻¹,fun z => ?_,?_⟩
      · simpa only [smul_inv_smul] using S.mv_inv (l (a⁻¹ • z))
      filter_upwards [u] with i ⟨t,c⟩
      exact ⟨t⁻¹,(E i).inv_mem c⟩
  obtain ⟨f,j,a⟩ := w
  exact ((show ∀ᶠ i in along, f i • u = g • u from j u).and a).mono fun _ m =>
    ⟨_,m.2.choose_spec,m.1⟩

lemma approximated_patch (v : X →* D) (q : Y →* D) (k : X ≤ S.K x) (l : Y ≤ S.K y)
    (h : z ∈ patch X Y x y) :
    ∀ᶠ i in along, z ∈ patch (S.induced i v x k) (S.induced i q y l) x y := by
  rcases h with m|m
  · exact (S.approximated_orbit v q k l m).mono fun _ u => Or.inl u
  exact (S.approximated_orbit v q k l m).mono fun _ u => Or.inr u

end Series
end
end GS
