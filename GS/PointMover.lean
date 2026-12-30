module

public import GS.NoLoss

@[expose] public section
namespace GS
open PSV SimpleGraph MulAction Subgroup Filter Topology MeasureTheory TopologicalSpace
open scoped Pointwise commutatorElement ENNReal
set_option maxHeartbeats 1300000
universe u v w z
noncomputable section
namespace PathLaw
open Series Sample
variable {d : Degrees} {h n i j t k : ℕ} {c : PairCode d}
local notation "o" => root d
local notation "δ" => SimpleGraph.dist (tree d)
variable (S : Series.{v} d h c) {μ : ProbabilityMeasure (Line d)} (L : Law S μ)

variable (l : Line d)

def Mobile : Set S.HH := ((past S l 0 0 : Set S.HH) ∩ (S.smallH.comap S.rho : Set S.HH)) ∩
  (width S 0 (site l 1) : Set S.HH)ᶜ

lemma mobile_compact : IsCompact (Mobile S l) :=
  ((past_compact S l 0 0).inter_right
    (Subgroup.isClosed_of_isOpen _ (S.H₀_open.preimage S.rho_cont :
      IsOpen (S.smallH.comap S.rho : Set S.HH)))).inter_right (width_co S 0 _).2.isClosed_compl

lemma remote_label (z : tail S l (-1)) :
    ∀ᶠ b : ℕ in atTop, ∀ j : ℕ, ∀ g ∈ memory S 0 b j l, S.rot g z.val = z.val := by
  obtain ⟨t,r⟩ := z.property
  filter_upwards [eventually_gt_atTop t] with b h
  intro j g m
  obtain ⟨i,u,v⟩ := r j
  have a := past_in S l b (-(j:ℤ)) (-1*i) (by omega) m.1
  rw [width,ite_eq_right (by omega : b ≠ 0)] at a
  exact a.2.2 z.val (S.fm _ h.le v)

lemma finite_mover (k : branches S l ≠ 1)
    (q : ∀ b : ℕ, ∃ j, remaining S b j l = branches S l) (E : Finset (tail S l (-1))) :
    ∃ g ∈ Mobile S l, ∀ z ∈ E, S.rot g z.val = z.val := by
  obtain ⟨b,h,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_all_finite E.finite_toSet).mpr (fun z _ => remote_label S l z))).exists
  obtain ⟨j,r⟩ := q b
  have t : ¬memory S 0 b j l ≤ width S 0 (site l 1) := by
    intro w
    exact k (r.symm.trans (relIndex_eq_one.mpr w))
  obtain ⟨g,m,f⟩ := Set.not_subset.mp t
  have z := past_in S l b (-(j:ℤ)) _ le_rfl m.1
  rw [width,ite_eq_right h.ne'] at z
  exact ⟨g,⟨⟨m.2,z.2.1⟩,f⟩,fun x u => e x u j g m⟩

theorem point_mover (k : branches S l ≠ 1)
    (q : ∀ b : ℕ, ∃ j, remaining S b j l = branches S l) :
    ∃ g ∈ Mobile S l, g ∈ pointFix S (tail S l (-1)) := by
  let C (z : tail S l (-1)) := (pointFix S {z.val} : Set S.HH)
  have f (E : Finset (tail S l (-1))) : (Mobile S l ∩ ⋂ z ∈ E, C z).Nonempty := by
    obtain ⟨g,h,w⟩ := finite_mover S l k q E
    refine ⟨g,h,Set.mem_iInter.mpr fun z => Set.mem_iInter.mpr fun a => ?_⟩
    rintro u (rfl : u = z.val)
    exact w _ a
  obtain ⟨g,h,u⟩ := (mobile_compact S l).inter_iInter_nonempty C (fun _ => point_closed S _) f
  exact ⟨g,h,fun z p => (Set.mem_iInter.mp u ⟨z,p⟩ : g ∈ pointFix S {z}) z rfl⟩

end PathLaw
end
end GS
