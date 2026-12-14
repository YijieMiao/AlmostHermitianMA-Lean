module

public import MAKH.ProfileEuler

@[expose] public section

/-!
# Projection onto linear profiles and the radial identity in MA §3.1

The scalar coordinate z has positive second moment σ². We keep σ
variable so the identities apply in particular to the interval with
normalized Lebesgue measure, where σ² = 1/3.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Real

namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : α → E} {z : α → ℝ} {σ q B : ℝ}

/-- The coefficient of the projection onto the functions x ↦ z(x) a. -/
def coeff (μ : Measure α) (z : α → ℝ) (h : α → E) : E :=
  (∫ x, z x ^ 2 ∂μ)⁻¹ • (∫ x, z x • h x ∂μ)

/-- The penalized quadratic cost in its original nonnegative form. -/
def cost (μ : Measure α) (z : α → ℝ) (B : ℝ) (h : α → E) : ℝ :=
  (∫ x, ‖h x‖ ^ 2 ∂μ) + B * ∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ

omit [CompleteSpace E] in
theorem coeff_moment (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    (∫ x, z x • h x ∂μ) = σ ^ 2 • coeff μ z h := by
  rw [coeff, hs, smul_inv_smul₀ (pow_ne_zero _ hσ.ne')]

omit [CompleteSpace E] in
private theorem moment_integrable (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => z x • h x) μ := by
  apply (hz.norm.integrable_mul hh.norm).mono'
    (hz.aestronglyMeasurable.smul hh.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => (norm_smul (z x) (h x)).le

theorem orthogonal_moment (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    (∫ x, z x • (h x - z x • coeff μ z h) ∂μ) = 0 := by
  simp_rw [smul_sub, smul_smul, ← sq]
  rw [integral_sub (moment_integrable hz hh) (hz.integrable_sq.smul_const _),
    integral_smul_const, hs, coeff_moment hσ hs, sub_self]

private theorem residual_square (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (b : E) :
    (∫ x, ‖h x - z x • b‖ ^ 2 ∂μ) = (∫ x, ‖h x‖ ^ 2 ∂μ) -
      2 * (σ ^ 2 * ⟪b, coeff μ z h⟫_ℝ) + σ ^ 2 * ‖b‖ ^ 2 := by
  have he (x : α) : ‖h x - z x • b‖ ^ 2 =
      ‖h x‖ ^ 2 - 2 * ⟪b, z x • h x⟫_ℝ + z x ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have hi := moment_integrable hz hh
  have hc := (hi.const_inner (𝕜 := ℝ) b).const_mul 2
  have hd : Integrable (fun x => ‖h x‖ ^ 2 - 2 * ⟪b, z x • h x⟫_ℝ) μ :=
    hh.norm.integrable_sq.sub hc
  simp_rw [he]
  rw [integral_add hd (hz.integrable_sq.mul_const _), integral_sub hh.norm.integrable_sq hc,
    integral_mul_const, integral_const_mul, integral_inner hi, coeff_moment hσ hs, hs,
    real_inner_smul_right]

/-- Exact least-squares identity, for every competing coefficient b. -/
theorem projection_identity (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (b : E) :
    (∫ x, ‖h x - z x • b‖ ^ 2 ∂μ) =
      (∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ) + σ ^ 2 * ‖coeff μ z h - b‖ ^ 2 := by
  rw [residual_square hz hh hσ hs b, residual_square hz hh hσ hs (coeff μ z h),
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm b]
  ring

theorem cost_identity (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    cost μ z B h = (1 + B) * (∫ x, ‖h x‖ ^ 2 ∂μ) - B * σ ^ 2 * ‖coeff μ z h‖ ^ 2 ∧
    cost μ z B h = σ ^ 2 * ‖coeff μ z h‖ ^ 2 +
      (1 + B) * (∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ) := by
  unfold cost
  rw [residual_square hz hh hσ hs, real_inner_self_eq_norm_sq]
  constructor <;> ring

theorem cost_bounds (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (hB : 0 ≤ B) :
    (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ cost μ z B h ∧
    cost μ z B h ≤ (1+B) * (∫ x, ‖h x‖ ^ 2 ∂μ) ∧
    σ * ‖coeff μ z h‖ ≤ √(cost μ z B h) := by
  have hr : 0 ≤ ∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  obtain ⟨h₁, h₂⟩ := cost_identity hz hh hσ hs B
  refine ⟨le_add_of_nonneg_right (mul_nonneg hB hr), ?_, ?_⟩
  · rw [h₁]
    exact sub_le_self _ (by positivity)
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, h₂]
    exact le_add_of_nonneg_right (by positivity)

/-- Pair the Euler equation with the displacement and integrate. -/
theorem radial_identity [IsProbabilityMeasure μ]
    (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hm : (∫ x, h x ∂μ) = 0)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) {G : E → E} {ℓ : E}
    (hel : ∀ᵐ x ∂μ, G (h x) = ℓ + q • ((1+B) • h x - B • (z x • coeff μ z h))) :
    (∫ x, ⟪G (h x), h x⟫_ℝ ∂μ) = q * cost μ z B h := by
  let a := coeff μ z h
  have he : (∫ x, ⟪G (h x), h x⟫_ℝ ∂μ) =
      ∫ x, ⟪ℓ, h x⟫_ℝ + q * ((1+B) * ‖h x‖ ^ 2 - B * ⟪a, z x • h x⟫_ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hel] with x hx
    rw [hx, inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  have hi := moment_integrable hz hh
  have hi' := hh.integrable (by norm_num)
  have h₁ := hh.norm.integrable_sq.const_mul (1+B)
  have h₂ := (hi.const_inner (𝕜 := ℝ) a).const_mul B
  have hd : Integrable (fun x => (1+B) * ‖h x‖ ^ 2 - B * ⟪a, z x • h x⟫_ℝ) μ :=
    h₁.sub h₂
  rw [he, integral_add (hi'.const_inner ℓ) (hd.const_mul q), integral_inner hi', hm,
    inner_zero_right, zero_add, integral_const_mul, integral_sub h₁ h₂,
    integral_const_mul, integral_const_mul, integral_inner hi, coeff_moment hσ hs,
    real_inner_smul_right, (cost_identity hz hh hσ hs B).1]
  dsimp only [a]
  rw [real_inner_self_eq_norm_sq, mul_assoc B]

end MAKH.Profile
