module

public import MAKH.ProfileMax
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The original weight as a function of P, and the small-scale
contradiction for the constrained orbit on a single tangent space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

def penalty (θ : ℝ → ℝ) (P : ℝ) := P * Real.exp (-gaugeI θ √P)

theorem penalty_derivative {R r L M : ℝ} {θ : ℝ → ℝ}
    (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) (hr : r ∈ Ioo 0 R)
    (hcost : M * penalty θ (r^2) = L*r^2) :
    HasDerivAt (fun t ↦ M * penalty θ t) ((2-θ r)*L/2) (r^2) := by
  have hr0 := hr.1
  have he : M * Real.exp (-gaugeI θ r) = L := by
    unfold penalty at hcost
    rw [Real.sqrt_sq hr0.le] at hcost
    exact mul_right_cancel₀ (pow_ne_zero 2 hr0.ne') (by linarith only [hcost] :
      M * Real.exp (-gaugeI θ r) * r^2 = L*r^2)
  have h := Real.hasDerivAt_sqrt (x := r^2) (by positivity)
  have h' : HasDerivAt (gaugeI θ) (θ r / r) (√(r^2)) := by
    rw [Real.sqrt_sq hr0.le]
    exact gaugeI_hasDerivAt hc hi hr
  have hd := ((hasDerivAt_id' (r^2)).mul (h'.comp (r^2) h).neg.exp).const_mul M
  convert hd using 1
  · funext t; simp [penalty]
  change (2 - θ r) * L / 2 =
    M * (1 * Real.exp (-gaugeI θ (√(r^2))) +
      r^2 * (Real.exp (-gaugeI θ (√(r^2))) * -(θ r / r * (1 / (2 * √(r^2))))))
  rw [Real.sqrt_sq hr0.le, ← he]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Once a maximizing profile and the variance estimate are available,
the scale cannot tend to zero. The cut-off depends on the fixed parameters
and precedes every choice of fiber function, profile, weight and L. -/
theorem no_small_max (b : OrthonormalBasis ι ℝ E) {Ω : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hmΩ : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : DiniAt Ω R (1/2)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      IntegrableOn (fun t ↦ θ t / t) (Ioc 0 (R/2)) ∧
      (fun r ↦ √(Ω r+r)) =o[𝓝[>] 0] θ ∧
      ∀ B K W : ℝ, 0 ≤ B → 0 ≤ K → 0 ≤ W →
      ∀ᶠ r in 𝓝[>] 0,
        let ε := √(Ω r+r)
        let p := 2-θ r
        ∀ (ρ L M : ℝ) (U : E → ℝ) (G : E → E) (h : ℝ → E),
        0 < ρ → 1 ≤ p → 0 < L → ε ≤ 1 → 2 * (K*L) ≤ p*L*(1+B) →
        Continuous U → Continuous G →
        (∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v) →
        (∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u) →
        (∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K*L * ‖u - v‖) →
        AEStronglyMeasurable h intervalLaw → (∫ x, h x ∂intervalLaw) = 0 →
        (∀ᵐ x ∂intervalLaw, ‖h x‖ ≤ ρ) → cost intervalLaw id B h = r^2 →
        (∫ x, U (h x) ∂intervalLaw) - U 0 = L*r^2 →
        M * penalty θ (r^2) = L*r^2 → 2*r/√(1/3) ≤ ρ/2 →
        (∀ u : ℝ → E, Integrable u intervalLaw → (∫ x, u x ∂intervalLaw) = 0 →
          (∀ᵐ x ∂intervalLaw, ‖u x‖ ≤ ρ) →
          (∫ x, U (u x) ∂intervalLaw) - U 0 ≤ M * penalty θ (cost intervalLaw id B u)) →
        (√(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
          (b i)‖^2 ∂intervalLaw) ≤ W*L*ε) → False := by
  obtain ⟨θ,hs,hmo,hint,ho,hg⟩ := second_order_scale hR hmΩ hn hi
  refine ⟨θ,hs,hmo,hint,ho,fun B K W hB hK hW ↦ ?_⟩
  have hC : 0 ≤ maxConstant B K W := by
    unfold maxConstant radialConstant lineConstant
    positivity
  filter_upwards [hg _ hC,Ioo_mem_nhdsGT (half_pos hR)] with r ht hr
  obtain ⟨he,_,ht⟩ := ht
  simp only [he] at ht
  intro ε p ρ L M U G h hρ hp hL hε hgap hU hG hDU hsm hlip hh hm hb hs' hD hcost hsmall hmax hvar
  have hA := penalty_derivative hs.continuousOn hint hr hcost
  rw [← hs'] at hA
  have hp' : p ≤ 2 := by
    have h0 : 0 ≤ 2 * maxConstant B K W * ε := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    change 2 * maxConstant B K W * ε < 2 - p at ht
    linarith
  apply not_le_of_gt ht
  refine max_scale b hρ hp hp' hL hr.1 hB hK hW (Real.sqrt_nonneg _) hε hgap
    hU hG hDU hsm hlip hh hm hb hs' hD hsmall hA ?_ hvar
  intro u hui hum hub
  rw [hs',hcost]
  linarith only [hD,hmax u hui hum hub]

end MAKH.Profile
