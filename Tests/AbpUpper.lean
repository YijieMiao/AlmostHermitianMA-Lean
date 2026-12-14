module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

example {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {p q : M} {K a D R : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hc : ChartBound n hw hχ K a D p q R)
    {u F G : M → ℝ} {b : ℝ}
    (h₀ : solution n hw hχ 0 G 0) (hG : ∀ y, |G y| ≤ K)
    (hu : solution n hw hχ u F b) (hneg : ∀ y, u y ≤ 0) (hq : u q = 0) :
    (a/4)^finrank ℝ E * μ.real (ball (0:E) 1) * (a/2) ≤
      D * ∫ x in ball 0 1, chartRead E p q R (upperCutoff a u) x ∂μ :=
  upper_chart μ ha hD hc h₀ hG hu hneg hq

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ (W : List (M × ℝ)) (A c : ℝ), 0 < A ∧ 0 < c ∧ (∀ P ∈ W, validPatch E P) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        c ≤ (atlasMeasure μ W).real {y | |u y| ≤ A} :=
  upper_contact_region μ hd hJ hw hχ

end MAKH.Abp
end
