module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {p q : M} {R : ℝ}
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ v F G : M → ℝ} {b c d a K D K₀ : ℝ}

example (hchart : ChartBound n hw hχ K a D p q R)
    (hφ : solution n hw hχ φ F b) (hv : solution n hw hχ v G c)
    (hF : ∀ y, |F y| ≤ K) (ha : 0 < a) (hD : 0 ≤ D)
    (hK : 0 ≤ K₀) (hvlo : ∀ y, -K₀ ≤ v y) (hd : 0 < d) (hd' : d ≤ K₀)
    (hmin : ∀ y, φ q - (1-d/(2*(K₀+a+1))) * v q ≤ φ y - (1-d/(2*(K₀+a+1))) * v y)
    (hq : φ q - (1-d/(2*(K₀+a+1))) * v q ≤ -d) :
    (a / (4 * (K₀+a+1))) ^ finrank ℝ E * μ.real (ball (0:E) 1) * d ^ (finrank ℝ E + 1) ≤
      2 * D * ∫ x in ball 0 1, |chartRead E p q R φ x - chartRead E p q R v x| ∂μ :=
  relative_chart_contact μ hchart hφ hv hF ha hD hK hvlo hd hd' hmin hq

end MAKH.Abp
end
