module

public import Mathlib.GroupTheory.Index

/-!
# The two maps in Section 6.4

Use X = Eₓ, H = Eₓᵧ, C = C(x), D = Eₑ / B and q the restriction to H
of the quotient homomorphism on Eₑ. Only C is assumed normal in X.
All statements allow infinite groups.
-/
@[expose] public section

namespace PSV
universe u v w
variable {X : Type u} [Group X] {D : Type v} [Group D]
variable {C H : Subgroup X}

/-- Every element of X has a decomposition c a, not assumed unique. -/
def Factors (C H : Subgroup X) : Prop :=
  ∀ x : X, ∃ c ∈ C, ∃ a : H, c * a.val = x

/-- Independence of the choice of decomposition. -/
theorem value_independent (q : H →* D) (kill : ∀ a : H, a.val ∈ C → q a = 1)
    {c c' : X} (hc : c ∈ C) (hc' : c' ∈ C) (a b : H)
    (eq : c * a.val = c' * b.val) : q a = q b := by
  have diff : a.val * b.val⁻¹ = c⁻¹ * c' := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, eq, mul_inv_cancel_right]
  have ok : (a * b⁻¹ : H).val ∈ C := by
    change a.val * b.val⁻¹ ∈ C
    rw [diff]
    exact C.mul_mem (C.inv_mem hc) hc'
  have e := kill _ ok
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

/-- The extension is characterized by agreement on H and vanishing on C. -/
theorem compatible_map [C.Normal] (dec : Factors C H)
    (q : H →* D) (kill : ∀ a : H, a.val ∈ C → q a = 1) :
    ∃! θ : X →* D, (∀ a : H, θ a.val = q a) ∧ C ≤ θ.ker := by
  unfold Factors at dec
  choose c hc a ha using dec
  let f : X → D := fun x => q (a x)
  have rule (z : X) (hz : z ∈ C) (b : H) : f (z * b.val) = q b :=
    value_independent q kill (hc _) hz _ b (ha _)
  have agree (b : H) : f b.val = q b := by
    simpa only [one_mul] using rule 1 C.one_mem b
  have vanish (z : X) (hz : z ∈ C) : f z = 1 := by
    simpa only [Subgroup.coe_one, mul_one, map_one] using rule z hz 1
  have prod (x y : X) : f (x * y) = f x * f y := by
    let z := c x * ((a x).val * c y * (a x).val⁻¹)
    have hz : z ∈ C := C.mul_mem (hc x) (Subgroup.Normal.conj_mem _ (hc y) _)
    have key : z * (a x * a y : H).val = x * y := by
      dsimp only [z, Subgroup.coe_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [ha y, ← mul_assoc, ha x]
    calc
      f (x * y) = f (z * (a x * a y : H).val) := congrArg f key.symm
      _ = q (a x * a y) := rule _ hz _
      _ = f x * f y := map_mul q _ _
  let θ : X →* D := { toFun := f, map_one' := vanish 1 C.one_mem, map_mul' := prod }
  refine ⟨θ, ⟨agree, fun {z} hz => vanish z hz⟩, ?_⟩
  rintro ψ ⟨ext, ker⟩
  apply MonoidHom.ext
  intro x
  have base : ψ (c x) = 1 := ker (hc x)
  calc
    ψ x = ψ (c x * (a x).val) := congrArg ψ (ha x).symm
    _ = q (a x) := by rw [map_mul, base, one_mul, ext]
    _ = θ x := rfl

/-- Elementwise form of ker θ = C B, where B = ker q inside H. -/
theorem kernel_product (dec : Factors C H) (q : H →* D) (θ : X →* D)
    (agree : ∀ a : H, θ a.val = q a) (vanish : C ≤ θ.ker) (x : X) :
    x ∈ θ.ker ↔ ∃ c ∈ C, ∃ a : H, a ∈ q.ker ∧ c * a.val = x := by
  constructor
  · intro hx
    obtain ⟨c, hc, a, rfl⟩ := dec x
    refine ⟨c, hc, a, ?_, rfl⟩
    rw [MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.mp (vanish hc), one_mul, agree] at hx
    exact hx
  · rintro ⟨c, hc, a, ha, rfl⟩
    rw [MonoidHom.mem_ker, map_mul, MonoidHom.mem_ker.mp (vanish hc), one_mul, agree]
    exact ha

/-- Equation (6.5) in abstract form. For the action f on Y, the kernel of q
maps inside the image of C since B ≤ Wₓ. -/
theorem kernel_image {M : Type w} [Group M] (f : X →* M)
    (dec : Factors C H) (q : H →* D) (θ : X →* D)
    (agree : ∀ a : H, θ a.val = q a) (vanish : C ≤ θ.ker)
    (small : ∀ a : H, a ∈ q.ker → f a.val ∈ C.map f) :
    θ.ker.map f = C.map f := by
  apply le_antisymm _ (Subgroup.map_mono vanish)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
  obtain ⟨c, hc, a, ha, rfl⟩ := (kernel_product dec q θ agree vanish x).mp hx
  rw [map_mul]
  exact (C.map f).mul_mem (Subgroup.mem_map.mpr ⟨c, hc, rfl⟩) (small a ha)

end PSV
