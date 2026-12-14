module
import MAKH
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic Bundle Metric Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

example (hJ : IsComplexField J) :
    BoundedWeak n J ωg u F ↔ PotentialAtlas J ωg ∧ UpperSemicontinuous u ∧
      ∀ m : M, BT.CoverAt n J ωg u F m :=
  boundedWeak_iff_cover hJ

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) :
    BoundedBT n J ωg u F ↔ PotentialAtlas J ωg ∧ UpperSemicontinuous u ∧
      ∀ m : M, BT.CoverAt n J ωg u F m :=
  boundedBT_iff_cover hJ hw hF

end MAKH.PaperOne
