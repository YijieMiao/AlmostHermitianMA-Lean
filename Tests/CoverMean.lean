module

import MAKH.OneChart
import Mathlib.Util.AssertNoSorry

noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart Bundle Set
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
    let K := fun x : s ↦ Metric.closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        (∫ x, u x ∂μ) = 0 →
        MeanSolution μ n hw hw u F 0 ∧ chartHolder p K e α u ≤ 2*C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder_mean hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm u hu μ hμ hzero
  have hres := hsol F hf hhold hm u hu μ
  dsimp only at hres
  simpa only [hzero,sub_zero] using And.intro hres.1 hres.2.2.1

end MAKH.PaperOne

assert_no_sorry MAKH.PaperOne.BoundedLineCover.translate
#print axioms MAKH.PaperOne.BoundedLineCover.translate
assert_no_sorry MAKH.PaperOne.BoundedLineCover.normalize
#print axioms MAKH.PaperOne.BoundedLineCover.normalize
assert_no_sorry MAKH.PaperOne.kahler_cover_holder_mean
#print axioms MAKH.PaperOne.kahler_cover_holder_mean
