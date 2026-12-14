module

import MAKH

open MAKH MAKH.Abp MAKH.Intrinsic MAKH.Strong MAKH.Chart Set Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  (J : E → E →L[ℝ] E) (η u : E → ℝ) (x : E)

example (k : ι) (y : E) :
    logFlux e J η u k y = η y * (η y * ((1 - u y)⁻¹ * fderiv ℝ u y (column e J k y))) := rfl

example [FiniteDimensional ℝ E] (ω : E → Tensor E)
    (hJ : ContDiffAt ℝ 1 J x) (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hk : u x ≤ 0)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : bgTrace e J ω x ≤ T) (he : ‖errorField e J η x‖ ≤ T) :
    η x * ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ≤
      (∑ k, fderiv ℝ (logFlux e J η u k) x (e k)) + (T + (T+1)^2) :=
  logFlux_estimate e J η u x ω hJ hj hη hη₀ hη₁ hu hk hp ht he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {J : E → E →L[ℝ] E} {z : E} (η : ContDiffBump z) {u : E → ℝ}

example (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, u x ≤ 0) (k : ι) :
    ContDiff ℝ 1 (logFlux e J η u k) :=
  logFlux_smooth e η hJ hu hk k

example (ω : E → Tensor E)
    (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ closedBall z η.rOut, ∀ X, J x (J x X) = -X)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, u x ≤ 0)
    (hp : ∀ x ∈ closedBall z η.rOut, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : ∀ x ∈ closedBall z η.rOut, bgTrace e J ω x ≤ T)
    (he : ∀ x ∈ closedBall z η.rOut, ‖errorField e J η x‖ ≤ T) :
    (∫ x in closedBall z η.rIn, ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ∂μ) ≤
      μ.real (closedBall z η.rOut) * (T + (T+1)^2) :=
  log_cutoff_energy e μ η ω hJ hj hu hk hp ht he

example {r : ℝ} (hr : 0 < r) {U : Set E} (ho : IsOpen U)
    (hsub : closedBall z r ⊆ U) (ω : E → Tensor E)
    (hJ : ∀ x ∈ U, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (hω : ContinuousOn ω U) :
    ∃ C : ℝ, ∀ u : E → ℝ, (∀ x ∈ U, ContDiffAt ℝ 2 u x) → (∀ x ∈ U, u x ≤ 0) →
      (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) →
      (∫ x in closedBall z r, ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ∂μ) ≤ C :=
  log_chart_energy μ hr ho hsub ω hJ hj hω
