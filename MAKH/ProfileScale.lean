module

public import MAKH.ProfileCost
public import MAKH.Gauge
public import MAKH.Modulus

@[expose] public section

/-! The averaging step in §3.4 and exclusion of arbitrarily small
positive scales. All constants are fixed before the choice of a scale. -/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {h : ℝ → E} {U : E → ℝ} {ℓ : E} {p L B r ε C : ℝ}

/-- Integrate the pointwise remainder, retaining the sign of the penalty. -/
theorem average_residual (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hr : 0 < r)
    (hh : MemLp h 2 μ) (hm : (∫ z, h z ∂μ) = 0)
    (hi : Integrable (fun z ↦ U (h z)) μ)
    (hs : cost μ id B h = r^2)
    (hD : (∫ z, U (h z) ∂μ) - U 0 = L*r^2)
    (he : ∀ᵐ z ∂μ, U (h z) - U 0 - ⟪ℓ,h z⟫_ℝ - p*L/2 * ‖h z‖^2 ≤ C * (L*r^2) * ε) :
    2 - p ≤ 2 * C * ε := by
  have hhi := hh.integrable (by norm_num)
  have hlin := hhi.const_inner (𝕜 := ℝ) ℓ
  have hquad := hh.norm.integrable_sq.const_mul (p*L/2)
  have hs' : (∫ z, ‖h z‖^2 ∂μ) ≤ r^2 := by
    rw [← hs, cost]
    exact le_add_of_nonneg_right (mul_nonneg hB (integral_nonneg fun _ ↦ sq_nonneg _))
  have hav := integral_mono_ae (((hi.sub (integrable_const (U 0))).sub hlin).sub hquad)
    (integrable_const (C * (L*r^2) * ε)) he
  rw [integral_sub' ((hi.sub (integrable_const (U 0))).sub hlin) hquad,
    integral_sub' (hi.sub (integrable_const (U 0))) hlin, integral_sub' hi (integrable_const _),
    integral_inner hhi, hm, inner_zero_right, sub_zero, integral_const_mul] at hav
  simp only [integral_const, probReal_univ, one_smul] at hav
  rw [hD] at hav
  apply le_of_mul_le_mul_right _ (show 0 < L*r^2 by positivity)
  linarith only [hav, mul_le_mul_of_nonneg_left hs' (show 0 ≤ p*L/2 by positivity)]

/-- Scale choice for the second variation. The same function works
for every finite error constant, even when that constant is large. -/
theorem second_order_scale {Ω : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : DiniAt Ω R (1/2)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      IntegrableOn (fun t ↦ θ t / t) (Ioc 0 (R/2)) ∧
      (fun r ↦ √(Ω r + r)) =o[𝓝[>] 0] θ ∧
      ∀ C : ℝ, 0 ≤ C → ∀ᶠ r in 𝓝[>] 0,
        let ψ := gaugePsi θ 2
        let p := fun t ↦ t * deriv ψ t / ψ t
        p r = 2 - θ r ∧ r * deriv p r ≤ 0 ∧ 2*C*√(Ω r+r) < 2 - p r := by
  obtain ⟨h₁,h₂,h₃⟩ := (scale_inputs hR hm hn).2 hi
  obtain ⟨θ,hs,hmo,hp,hint,ho,_,_,hg⟩ := scale_lemma hR h₁ h₂ h₃
  refine ⟨θ,hs,hmo,hint,ho,fun C hC ↦ ?_⟩
  have hpos : 0 < 2*C+1 := by positivity
  filter_upwards [hg 2 (.inr rfl),Asymptotics.isLittleO_iff.mp ho (inv_pos.mpr hpos),
    self_mem_nhdsWithin] with r h hr ht
  obtain ⟨he,_,hd⟩ := h
  norm_num only [Nat.cast_ofNat] at he
  refine ⟨he,hd,?_⟩
  have hθ := hp r ht
  simp only [Real.norm_eq_abs, abs_of_pos hθ, abs_of_nonneg (Real.sqrt_nonneg _)] at hr
  have hmul := (le_inv_mul_iff₀ hpos).mp hr
  have hsqrt : 0 ≤ √(Ω r+r) := Real.sqrt_nonneg _
  simp only [he]
  rcases hsqrt.eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    linarith only [hθ]
  · linarith only [hmul,hz]

end MAKH.Profile
