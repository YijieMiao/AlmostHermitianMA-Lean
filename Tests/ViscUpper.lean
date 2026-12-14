module

import MAKH

noncomputable section
open Metric Filter Topology Set Bundle MeasureTheory
open MAKH MAKH.AH MAKH.Strong
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {φ v F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ht : PositiveUpper n hw hχ v F b)
    (p : M) (z : E) (hz : z ∈ (extChartAt I₀ p).target)
    (q : E → ℝ) (hq : ContDiffAt ℝ 2 q z)
    (hm : IsLocalMax (localPotential E v p - q) z)
    (hp : ∀ X, X ≠ 0 → 0 < localForm (inFrame J p) (inFrameForm ωg p) q z X (inFrame J p z X)) :
    ∃ r, testDensity n hw hχ p z q r ∧ Real.exp (F ((extChartAt I₀ p).symm z) + b) ≤ r :=
  PositiveUpper.c2 hd hJ ht p z hz q hq hm hp

example [CompactSpace M] [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : UpperSemicontinuous v)
    (hn : sSup (Set.range v) = 0) (ht : PositiveUpper n hw hχ v F b) : v = φ :=
  upper_unique hd hJ hu hv hn ht

end

section
open MAKH.BT
variable [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    {J : E →L[ℝ] E} {v : Fin n → E} {z : E} {R : ℝ} {u f q : E → ℝ}

example (hJ : ∀ X, J (J X) = -X) (h : Approx J v z R u f)
    (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R)
    (hq : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X : E, 0 ≤ Jet.d2 q y X X + Jet.d2 q y (J X) (J X))
    (hm : IsLocalMax (u-q) z) :
    f z ≤ density J v q z :=
  upper_contact hJ h hf hR hq hs hm

end

