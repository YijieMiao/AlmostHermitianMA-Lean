module

public import MAKH.ProfileExchange

@[expose] public section

/-!
# Deactivation of the radius constraint and the Euler equation

In MA §3.1 take q = pL, G = DU and K = 3 C_* L. The coordinate z may
be any mean-zero random variable with values in [-1,1]. We prove the
Euler equation almost everywhere for the measurable maximizing field.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace Real

namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h R : α → E} {ρ q B K : ℝ} {a : E} {z : α → ℝ}

/-- An interior stationary field has constant first variation. We test
directly against a sufficiently small multiple of the centered field. -/
theorem stationary_interior (hρ : 0 < ρ) (hR : Integrable R μ)
    (hK : 0 ≤ K) (hRK : ∀ᵐ x ∂μ, ‖R x‖ ≤ K)
    (hsmall : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ / 2) (hv : Stationary μ ρ h R) :
    ∀ᵐ x ∂μ, R x = ∫ y, R y ∂μ := by
  let m := ∫ y, R y ∂μ
  let t := (ρ / 2) / (2 * K + 1)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hm : ‖m‖ ≤ K := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hRK
  have he : t * (2 * K + 1) = ρ / 2 := div_mul_cancel₀ _ (by positivity)
  have hr : MemLp R 2 μ := MemLp.of_bound hR.aestronglyMeasurable K hRK
  have hc : MemLp (fun x => R x - m) 2 μ := hr.sub (memLp_const _)
  let Z := fun x => t • (R x - m)
  have hi : Integrable Z μ := (hc.integrable (by norm_num)).smul t
  have hz : (∫ x, Z x ∂μ) = 0 := by
    dsimp only [Z, m]
    rw [integral_smul, centered_integral_eq_zero hR, smul_zero]
  have hb : ∀ᵐ x ∂μ, ‖h x + Z x‖ ≤ ρ := by
    filter_upwards [hsmall, hRK] with x hx hx'
    apply (norm_add_le _ _).trans
    dsimp only [Z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hu : ‖R x - m‖ ≤ 2 * K + 1 := by linarith only [norm_sub_le (R x) m, hx', hm]
    linarith only [he, hx, mul_le_mul_of_nonneg_left hu ht.le]
  have hle := hv Z hi hz hb
  dsimp only [Z, m] at hle
  simp_rw [real_inner_smul_right] at hle
  rw [integral_const_mul, centered_pairing_eq hr] at hle
  have hn : (∫ x, ‖R x - m‖ ^ 2 ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
    exact nonpos_of_mul_nonpos_right hle ht
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hc.norm.integrable_sq).mp hn
  filter_upwards [ha] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-- Residual in the fiber first variation, after identifying covectors
and vectors by the metric in the tangent space. -/
def residual (G : E → E) (q B : ℝ) (a : E) (s : ℝ) (u : E) : E :=
  G u - q • ((1 + B) • u - B • (s • a))

variable {G : E → E}

omit [CompleteSpace E] in
/-- Pointwise cancellation of the positive gap. The case u = v is included. -/
theorem gap_estimate {s t : ℝ} {u v : E} (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B)) (hg : ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hs : 0 ≤ ⟪residual G q B a s u - residual G q B a t v, u - v⟫_ℝ) :
    ‖u - v‖ ≤ 2 * B / (1 + B) * ‖a‖ * |s - t| := by
  have he : residual G q B a s u - residual G q B a t v =
      G u - G v - q • ((1 + B) • (u - v) - B • ((s - t) • a)) := by
    unfold residual
    rw [smul_sub (1 + B), sub_smul]
    simp only [smul_sub]
    abel
  rw [he, inner_sub_left, real_inner_smul_left, inner_sub_left ((1 + B) • (u - v)),
    real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left] at hs
  have hu := (le_abs_self _).trans ((abs_real_inner_le_norm (G u - G v) (u - v)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  have ha := (le_abs_self _).trans (abs_real_inner_le_norm ((s - t) • a) (u - v))
  rw [norm_smul, Real.norm_eq_abs] at ha
  rcases (norm_nonneg (u - v)).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 1 + B)).2
  apply le_of_mul_le_mul_right _ (mul_pos hq hp)
  linarith only [hs, hu, mul_le_mul_of_nonneg_left ha (mul_nonneg hq.le hB),
    mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖u - v‖)]

/-- Pairwise Lipschitz control from the one-sided variational inequality,
without a regularity assumption on the measurable profile. -/
theorem exchange_lipschitz (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : Integrable h μ) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ 2 * B / (1 + B) * ‖a‖ * |z x - z y| := by
  have hs := ae_ae_of_ae_prod (exchange_sign hh hR hb hv)
  filter_upwards [hs, hb] with x hx hx'
  filter_upwards [hx, hb] with y hy hy'
  exact gap_estimate hq hB hgap (hg _ _ hx' hy') hy

private theorem unit_difference {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |s - t| ≤ 1 - s * t := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 1 + s by linarith) (sub_nonneg.mpr ht₂)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs₂) (show 0 ≤ 1 + t by linarith)]

/-- Averaging the pairwise estimate gives the sharp uniform constant needed
for deactivation. The bound |s-t| ≤ 1-st also works for nonsymmetric laws
with zero mean on [-1,1]. -/
theorem mean_zero_bound (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0)
    (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1) (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hl : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ D * |z x - z y|) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ D := by
  filter_upwards [hl, hzb] with x hx hx'
  have hi : Integrable (fun y => 1 - z x * z y) μ :=
    (integrable_const _).sub (hz.const_mul _)
  have ht : ‖∫ y, h x - h y ∂μ‖ ≤ ∫ y, D * (1 - z x * z y) ∂μ := by
    apply norm_integral_le_of_norm_le (hi.const_mul D)
    filter_upwards [hx, hzb] with y hy hy'
    exact hy.trans (mul_le_mul_of_nonneg_left (unit_difference hx' hy') hD)
  rw [integral_sub (integrable_const _) hh, integral_const, hm, probReal_univ, one_smul, sub_zero,
    integral_const_mul, integral_sub (integrable_const _) (hz.const_mul _),
    integral_const, integral_const_mul, hzm, probReal_univ, one_smul, mul_zero, sub_zero,
    mul_one] at ht
  exact ht

/-- Quantitative removal of the pointwise constraint. For the manuscript
σ² = 1/3, r² = P(h), and the ratio bound follows from orthogonal projection. -/
theorem profile_bound (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x)))
    {σ r : ℝ} (hσ : 0 < σ) (ha : σ * ‖a‖ ≤ r) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ 2 * r / σ := by
  have hl := exchange_lipschitz hq hB hgap hg hh hb hR hv
  have ht := mean_zero_bound hz hzm hzb hh hm (by positivity : 0 ≤ 2 * B / (1+B) * ‖a‖) hl
  filter_upwards [ht] with x hx
  have hcoef : 2 * B / (1+B) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply (le_div_iff₀ hσ).mpr
  have hu := hx.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg a))
  linarith only [mul_le_mul_of_nonneg_right hu hσ.le, ha]

omit [CompleteSpace E] in
private theorem residual_bound (hρ : 0 < ρ) (hq : 0 < q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    {u : E} {s : ℝ} (hu : ‖u‖ ≤ ρ) (hs : |s| ≤ 1) :
    ‖residual G q B a s u‖ ≤ K * ρ + ‖G 0‖ + q * ((1 + B) * ρ + B * ‖a‖) := by
  have hgu : ‖G u‖ ≤ K * ρ + ‖G 0‖ := by
    have h' := hg u 0 hu (by simpa using hρ.le)
    rw [sub_zero] at h'
    exact (norm_le_norm_sub_add (G u) (G 0)).trans
      (add_le_add (h'.trans (mul_le_mul_of_nonneg_left hu hK)) le_rfl)
  apply (norm_sub_le _ _).trans
  apply add_le_add hgu
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
  apply mul_le_mul_of_nonneg_left _ hq.le
  apply (norm_sub_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB,
    abs_of_nonneg (show 0 ≤ 1 + B by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs) hB)

/-- Euler relation after removal of the radius constraint. The multiplier
is constructed as the expectation of the residual. -/
theorem euler_ae (hρ : 0 < ρ) (hq : 0 < q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x)))
    {σ r : ℝ} (hσ : 0 < σ) (ha : σ * ‖a‖ ≤ r) (hr : 2 * r / σ ≤ ρ / 2) :
    ∃ ℓ : E, ∀ᵐ x ∂μ, G (h x) = ℓ + q • ((1+B) • h x - B • (z x • a)) := by
  have hx := profile_bound hq hB hgap hg hz hzm hzb hh hm hb hR hv hσ ha
  have hsmall : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ / 2 := hx.mono fun _ ht => ht.trans hr
  have hbound : ∀ᵐ x ∂μ, ‖residual G q B a (z x) (h x)‖ ≤
      K * ρ + ‖G 0‖ + q * ((1 + B) * ρ + B * ‖a‖) := by
    filter_upwards [hb, hzb] with x hu hs
    exact residual_bound hρ hq hB hK hg hu hs
  have hconst := stationary_interior hρ hR (by positivity) hbound hsmall hv
  exact ⟨_, hconst.mono fun x ht => sub_eq_iff_eq_add.mp ht⟩

end MAKH.Profile
