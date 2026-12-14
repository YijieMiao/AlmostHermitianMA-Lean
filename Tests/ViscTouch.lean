module

import MAKH

open MAKH MAKH.AH MAKH.Strong Bundle Filter Set Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ} {v F : M → ℝ} {c : ℝ}

example (p : M) (z : E) (q : E → ℝ) (a : ℝ) :
    testCone J ωg p z (fun y ↦ q y + a) ↔ testCone J ωg p z q :=
  testCone_translate J ωg p z q a

example (p : M) (z : E) (q : E → ℝ) (a r : ℝ) :
    testDensity n hw hχ p z (fun y ↦ q y + a) r ↔ testDensity n hw hχ p z q r :=
  testDensity_translate hw hχ p z q a r

-- Both tests literally touch at z, expressed here using the inverse chart.
example : viscosity n hw hχ v F c ↔
    Continuous v ∧ sSup (range v) = 0 ∧
    ∀ (p : M) (z : E), z ∈ (extChartAt 𝓘(ℝ,E) p).target →
      ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → q z = v ((chartAt E p).symm z) →
        ((∀ᶠ y in 𝓝 z, v ((chartAt E p).symm y) ≤ q y) →
          testCone J ωg p z q ∧ ∃ r, testDensity n hw hχ p z q r ∧
            Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c) ≤ r) ∧
        ((∀ᶠ y in 𝓝 z, q y ≤ v ((chartAt E p).symm y)) →
          testCone J ωg p z q → ∃ r, testDensity n hw hχ p z q r ∧
            r ≤ Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c)) :=
  viscosity_iff_touch
