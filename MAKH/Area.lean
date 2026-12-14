module

public import MAKH.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! MA §2.2. The real Jacobian inequality is applied without injectivity.
All measures of subsets of the coordinate ball are finite. -/
open Set Metric MeasureTheory
open scoped ENNReal

namespace MAKH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {w : E → ℝ}

theorem slope_area (hs : MeasurableSet S) (hw : ∀ x ∈ S, ContDiffAt ℝ 2 w x) :
    μ (gradient w '' S) ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ (gradient w) x).det| ∂μ := by
  refine addHaar_image_le_lintegral_abs_det_fderiv μ hs fun x hx => ?_
  have hd := ((hw x hx).fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hd' : DifferentiableAt ℝ (gradient w) x :=
    ((InnerProductSpace.toDual ℝ E).symm.differentiableAt.comp x hd)
  exact hd'.hasFDerivAt.hasFDerivWithinAt

theorem contact_volume {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hs : MeasurableSet S) (hb : S ⊆ ball 0 1) (hw : ∀ x ∈ S, ContDiffAt ℝ 2 w x)
    (hc : ball 0 r ⊆ gradient w '' S)
    (hd : ∀ x ∈ S, |(fderiv ℝ (gradient w) x).det| ≤ D) :
    r ^ Module.finrank ℝ E * μ.real (ball 0 1) ≤ D * μ.real S := by
  have hi : μ (ball 0 r) ≤ ENNReal.ofReal D * μ S := by
    refine ((measure_mono hc).trans (slope_area μ hs hw)).trans ?_
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hs fun x hx =>
      ENNReal.ofReal_le_ofReal (hd x hx))
  rw [μ.addHaar_ball_of_pos _ hr] at hi
  have hf : μ S ≠ ⊤ := ((measure_mono hb).trans_lt measure_ball_lt_top).ne
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hi
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at ht

/-- The final integration in the tilted coordinate ball. An explicit
coefficient makes the uniformity in d visible. -/
theorem contact_L1 {d a K D : ℝ} (hd : 0 < d) (ha : 0 < a) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hs : MeasurableSet S) (hb : S ⊆ ball 0 1)
    (hw : ∀ x ∈ S, ContDiffAt ℝ 2 w x)
    (hc : ball 0 (a * (d / (2 * (K + a + 1))) / 2) ⊆ gradient w '' S)
    (hdet : ∀ x ∈ S, |(fderiv ℝ (gradient w) x).det| ≤ D)
    {u : E → ℝ} (hi : IntegrableOn u (ball 0 1) μ)
    (hu : ∀ x ∈ S, u x ≤ -d + (K + a/2) * (d / (2 * (K + a + 1)))) :
    (a / (4 * (K + a + 1))) ^ Module.finrank ℝ E * μ.real (ball 0 1) *
      d ^ (Module.finrank ℝ E + 1) ≤ 2 * D * ∫ x in ball 0 1, |u x| ∂μ := by
  have hx : 0 < a * (d / (2 * (K + a + 1))) / 2 := by positivity
  have hv := contact_volume μ hx hD hs hb hw hc hdet
  have hε : (K + a/2) * (d / (2 * (K + a + 1))) ≤ d/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hd, mul_pos ha hd]
  have hf : μ S ≠ ⊤ := ((measure_mono hb).trans_lt measure_ball_lt_top).ne
  have hl : μ.real S * (d/2) ≤ ∫ x in S, |u x| ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const hf) (IntegrableOn.mono_set hi.abs hb) hs ?_
    intro x hx'
    linarith only [hu x hx', hε, neg_le_abs (u x)]
  have hi' := hl.trans (setIntegral_mono_set hi.abs (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun _ hz => hb hz))
  rw [show a * (d / (2 * (K + a + 1))) / 2 = a / (4 * (K + a + 1)) * d by
        field_simp; ring, mul_pow] at hv
  calc
    _ = d * ((a / (4 * (K + a + 1))) ^ Module.finrank ℝ E * d ^ Module.finrank ℝ E *
        μ.real (ball 0 1)) := by rw [pow_succ]; ring
    _ ≤ d * (D * μ.real S) := mul_le_mul_of_nonneg_left hv hd.le
    _ = 2 * D * (μ.real S * (d/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi' (by positivity)

end MAKH
