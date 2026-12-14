module

import MAKH
import Mathlib.Util.AssertNoSorry
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000


example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedWeak n J ωg u F →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        let w := fun x => u x - ∫ y, u y ∂μ
        MeanSolution μ n hw hw w F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = w ∧ c = 0) ∧
        chartHolder p K e α w ≤ 2*C ∧ ReferenceBounds J ωg ωg C w ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V w (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V w (p a)) (e j) (e k) x y ≤ C :=
  MAKH.PaperOne.kahler_holder_mean hd hn hJ hw hg hcl

end MAKH.PaperOne

assert_no_sorry MAKH.AH.MeanSolution
#print axioms MAKH.AH.MeanSolution
assert_no_sorry MAKH.AH.solution_mean
#print axioms MAKH.AH.solution_mean
assert_no_sorry MAKH.AH.mean_unique
#print axioms MAKH.AH.mean_unique
assert_no_sorry MAKH.AH.mean_derivatives
#print axioms MAKH.AH.mean_derivatives
assert_no_sorry MAKH.AH.mean_quotient
#print axioms MAKH.AH.mean_quotient
assert_no_sorry MAKH.AH.mean_chartC2
#print axioms MAKH.AH.mean_chartC2
assert_no_sorry MAKH.AH.mean_chartHolder
#print axioms MAKH.AH.mean_chartHolder
assert_no_sorry MAKH.AH.cover_global_value
#print axioms MAKH.AH.cover_global_value
assert_no_sorry MAKH.AH.centered_range
#print axioms MAKH.AH.centered_range
assert_no_sorry MAKH.AH.solution_mean_estimates
#print axioms MAKH.AH.solution_mean_estimates
assert_no_sorry MAKH.BT.DecreasesTo.translate
#print axioms MAKH.BT.DecreasesTo.translate
assert_no_sorry MAKH.BT.density_translate
#print axioms MAKH.BT.density_translate
assert_no_sorry MAKH.BT.WeakEquation.translate
#print axioms MAKH.BT.WeakEquation.translate
assert_no_sorry MAKH.PaperOne.BoundedWeak.translate
#print axioms MAKH.PaperOne.BoundedWeak.translate
assert_no_sorry MAKH.PaperOne.BoundedWeak.normalize
#print axioms MAKH.PaperOne.BoundedWeak.normalize
assert_no_sorry MAKH.centered_translate
#print axioms MAKH.centered_translate
assert_no_sorry MAKH.PaperOne.kahler_holder_mean
#print axioms MAKH.PaperOne.kahler_holder_mean
