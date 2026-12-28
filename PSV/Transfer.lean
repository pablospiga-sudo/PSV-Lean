module

public import PSV.Trace

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology
open scoped Pointwise commutatorElement
set_option maxHeartbeats 2000000
universe u v w z
noncomputable section
@[instance_reducible] def firstAction (G : Type u) (D : Type w) (V : Type v)
    [Group G] [Group D] [MulAction G V] : MulAction (G × D) V :=
  MulAction.compHom V (MonoidHom.fst G D)

namespace Series
variable {d h n i j : ℕ} {c : PairCode d}
variable (S : Series.{v} d h c) {x y z u w : Node d}

namespace Chosen
variable {S} {a : LC S.Bar} {C : Subgroup S.H} {r g : S.H}
variable (p : S.Chosen a (root d) y C) (m : S.Atom a) (e : (tree d).Adj (root d) y)
variable (t : r ∈ S.holder a) (l : r • root d = y) (b : r • y = root d)
local notation "o" => root d
local notation "X₁" => S.piece a (root d) y C
local notation "T₁" => S.pin a (root d) y
local notation "E₁" => S.door a (root d) y
local notation "W₁" => S.localKer a (root d) y C
local notation "B₁" => W₁ ⊓ cj r W₁

variable {D : Type} [Group D]
variable (v : (S.piece a (root d) y C) →* D) (q : (S.door a (root d) y) →* D)
variable (compat : ∀ g ∈ S.pin a (root d) y, ∀ u, traceMap v g u ↔ traceMap q g u)
variable (triv : ∀ g : S.H, (∀ z ∈ stars (root d) y, g • z = z) → traceMap q g 1)
include compat triv
lemma edge_trace {k : S.H} {u : D} (h : traceMap q g u) (f : agreesOn (stars o y) k g)
    (w : k • o = o) (z : k • y = y) : traceMap v k u := by
  have i : traceMap q k u := h.adjust (triv _ (fun b m => by rw [mul_smul,f _ m,inv_smul_smul]))
  exact (compat k ⟨⟨i.choose.1,mem_stabilizer_iff.mpr w⟩,mem_stabilizer_iff.mpr z⟩ u).mpr i

local instance act (n : ℕ) : MulAction ((S.term n).G × D) (Node d) :=
  firstAction _ _ _
omit compat triv in
include p in
lemma vfix : X₁ ≤ S.K o := p.up.trans inf_le_right

include p e t l b
theorem transfer_edge :
    ∀ᶠ i in along, TreeEdge (S.induced i v o p.vfix)
      (S.approx r i,q ⟨r,reversed t l b⟩) y := by
  filter_upwards [S.back_finite o o (S.disk_fin o 2),
    S.on_finite r ((S.disk_fin o 1).union (S.disk_fin y 1))] with i back h
  have f : S.approx r i • o = y := (h o (Or.inl (by simp [disk]))).trans l
  have z : S.approx r i • y = o := (h y (Or.inr (by simp [disk]))).trans b
  have fix {k : (S.term i).G × D} (u : k ∈ S.induced i v o p.vfix) : k.1 • o = o := by
    obtain ⟨a,n,j⟩ := S.induced_mem.mp u
    exact (j _ (by simp [disk])).trans (mem_stabilizer_iff.mp (p.vfix n.choose))
  refine ⟨fun g => (S.term i).D.act g.1,e,fun _ n => mem_stabilizer_iff.mpr (fix n),f,z,?_⟩
  intro k u j
  change k.1 • y = y at j
  obtain ⟨a',n,eq⟩ := S.induced_mem.mp u
  have v' : a' • y = y := (eq _ (show y ∈ disk o 2 from
    (dist_eq_one_iff_adj.mpr e).le.trans (by decide : 1 ≤ 2))).symm.trans j
  have ma : a' ∈ T₁ := p.at_pin ▸ (show a' ∈ X₁ ⊓ S.K y from ⟨n.choose,mem_stabilizer_iff.mpr v'⟩)
  have tr := (compat a' ma _).mp n
  let s := S.approx r i
  have w : (s*k.1*s) • o = o := by rw [mul_smul,f,mul_smul,j,z]
  have w' : (s*k.1*s) • y = y := by rw [mul_smul,z,mul_smul,fix u,f]
  obtain ⟨c',mc⟩ := back _ w
  have small : agreesOn (stars o y) c' (r*a'*r) := by
    intro x hx
    have ri := S.perm_stars (reversed t l b) hx
    have ar := S.perm_stars tr.choose ri
    rw [← mc _ (star_subset e hx),mul_smul,mul_smul,mul_smul,mul_smul]
    exact (by change S.approx r i • (k.1 • (S.approx r i • x)) = _
              rw [h _ hx,eq _ (star_subset e ri),h _ ar])
  have rt : traceMap q r (q ⟨r,reversed t l b⟩) := ⟨_,rfl⟩
  exact S.induced_mem.mpr ⟨c',edge_trace v q compat triv ((rt.mul tr).mul rt) small
    ((mc _ (by simp [disk])).symm.trans w)
    ((mc _ (star_subset e (Or.inr (by simp [disk])))).symm.trans w'),mc⟩
end Chosen
end Series

end
end PSV
