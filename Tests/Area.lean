module

import MAKH

open MAKH MeasureTheory Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

-- The Jacobian estimate uses the Frechet derivative of the actual gradient.
example {S : Set E} {w : E → ℝ} (hs : MeasurableSet S) (hw : ∀ x ∈ S, ContDiffAt ℝ 2 w x) :
    μ (gradient w '' S) ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ (gradient w) x).det| ∂μ :=
  slope_area μ hs hw
example {φ v : E → ℝ} {d a K D : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hv : ∀ x ∈ ball (0 : E) 1, -K ≤ v x)
    (hi : IntegrableOn (fun x => φ x - v x) (ball 0 1) μ) :
    let ε := d / (2 * (K + a + 1))
    let w₀ := fun x => φ x - (1 - ε) * v x
    let w := fun x => w₀ x + a * ε * ‖x‖ ^ 2
    ContinuousOn w₀ (closedBall 0 1) → ContDiffOn ℝ 2 w₀ (ball 0 1) →
    IsMinOn w₀ (closedBall 0 1) 0 → w₀ 0 ≤ -d →
    (∀ x ∈ contactSet w (a*ε), |(fderiv ℝ (gradient w) x).det| ≤ D) →
    (a / (4 * (K + a + 1))) ^ Module.finrank ℝ E * μ.real (ball 0 1) *
      d ^ (Module.finrank ℝ E + 1) ≤ 2 * D * ∫ x in ball 0 1, |φ x - v x| ∂μ :=
  relative_contact μ hd ha hK hD hv hi
