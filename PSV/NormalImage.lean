module

public import PSV.PointMover

@[expose] public section
namespace PSV
open SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

variable (T : Set S.D)

lemma point_push {a : S.HH} (u : a ∈ guardSet S T) :
    cj a (pointFix S T) ≤ pointFix S T := by
  rintro _ ⟨b,h,rfl⟩ z m
  have v := u.2 (S.rot a⁻¹ z)
  rw [S.rot_cancel] at v
  change S.rot (a*b*a⁻¹) z = z
  rw [S.rot_mul,S.rot_mul,h _ (v.mpr m),S.rot_cancel]

lemma point_loc (e : IsOpen (guardSet S T : Set S.HH)) : LocN (pointFix S T) :=
  (near_open e).mono fun _ m =>
    norm_of_cj (point_push S T m) (point_push S T ((guardSet S T).inv_mem m))

/-- The full pointwise fixator inside the joint vertex group suffices. -/
def jointFix := Joint S ⊓ pointFix S T

lemma jointFix_compact : IsCompact (jointFix S T : Set S.HH) :=
  (S.upstairs_open o).1.inter_right (point_closed S T)

lemma jointFix_loc (e : IsOpen (guardSet S T : Set S.HH)) : LocN (jointFix S T) :=
  (open_loc (S.upstairs_open o).2).inf (point_loc S T e)

lemma nonquiet (l : Line d) {g : S.HH} (m : g ∈ Mobile S l) : S.rho g ∉ delta S.H := by
  intro u
  have p := m.1.1
  have e := past_in S l 0 0 (-1) (by decide) p
  rw [width_zero] at e
  have b : S.rho g ∈ arcGroup S.smallH o (site l (-1)) ⊓ delta S.H :=
    ⟨⟨m.1.2,past_root S 0 l p,e⟩,u⟩
  rw [S.delta_arc (site_adj l (-1) rfl),Subgroup.mem_bot] at b
  apply m.2
  rw [width_zero]
  change S.rho g ∈ S.K _
  rw [b];exact one_mem _

lemma large_image (e : IsOpen (guardSet S T : Set S.HH)) (l : Line d)
    {g : S.HH} (m : g ∈ Mobile S l) (f : g ∈ pointFix S T) :
    Infinite ((jointFix S T).map S.rho) := by
  constructor
  intro t
  have p := LocN.image S.rho_open (jointFix_loc S T e)
  have v : S.rho g ∈ (jointFix S T).map S.rho := ⟨g,⟨past_root S 0 l m.1.1,f⟩,rfl⟩
  exact nonquiet S l m (thin_quiet p (finite_thin t) v)

lemma too_many_fixed (h : S.FixedFinite) (e : IsOpen (guardSet S T : Set S.HH))
    (l : Line d) {g : S.HH} (m : g ∈ Mobile S l) (f : g ∈ pointFix S T) : T.Finite := by
  have v := h _ (jointFix_compact S T) (jointFix_loc S T e) (large_image S T e l m f)
  have q : {z : S.D | ∀ a ∈ jointFix S T, a.val.2 z = z}.Finite := v
  exact q.subset fun z b a t => t.2 z b

end PathLaw
end
end PSV
