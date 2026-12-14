module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Module
open scoped Manifold ContDiff
namespace MAKH.Chu
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.CTW MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (J : E → E →L[ℝ] E) (u : E → ℝ) (x X Y : E) :
    type11 (J x) (ddc J (fun z => u z / 2) x) X Y = complexHessian J u x X Y :=
  half_potential J u x X Y

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {n : ℕ}

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (φ : M → ℝ) :
    (∀ (p : M) (z X Y : E), type11 (inFrame J p z)
      (ddc (inFrame J p) (localPotential E (fun q => φ q / 2) p) z) X Y =
      complexHessian (inFrame J p) (localPotential E φ p) z X Y) ∧
    ∃! v : M → ℝ, TraceDensity n hw hw φ v ∧
      ∀ p, (n:ℝ) • (realWedge (atCenter ωg p) (center_skew hw p) ^ (n-1) *
        realWedge (direction (inFrame J p) (localPotential E φ p) (chartAt E p p))
          (direction_skew _ _ _)) =
        (v p - (n:ℝ)) • realWedge (atCenter ωg p) (center_skew hw p) ^ n :=
  normalization hd hj hw φ

end MAKH.Chu

assert_no_sorry MAKH.Chu.half_potential
#print axioms MAKH.Chu.half_potential
assert_no_sorry MAKH.Chu.normalization
#print axioms MAKH.Chu.normalization
