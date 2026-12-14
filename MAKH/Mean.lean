module

public import MAKH.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

open MeasureTheory Set
namespace MAKH

/-- MA §4.5. On a compact space with a probability measure, changing to the
mean-zero normalization changes the zeroth-order norm by at most the old one. -/
theorem zero_mean {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ] (v : C(M, ℝ)) :
    let w := v - ContinuousMap.const M (∫ x, v x ∂μ)
    (∫ x, w x ∂μ) = 0 ∧ ‖w-v‖ ≤ ‖v‖ ∧ |‖w‖ - ‖v‖| ≤ ‖v‖ := by
  intro w
  have hi : Integrable v μ := by
    rw [← integrableOn_univ]
    exact v.continuous.continuousOn.integrableOn_compact isCompact_univ
  have hm := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (fun x => v.norm_coe_le_norm x))
  rw [probReal_univ, mul_one] at hm
  have hw : ‖w - v‖ ≤ ‖v‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    change ‖v x - (∫ y, v y ∂μ) - v x‖ ≤ ‖v‖
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hm
  refine ⟨?_,hw,(abs_norm_sub_norm_le w v).trans hw⟩
  change (∫ x, v x - (∫ y, v y ∂μ) ∂μ) = 0
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Derivatives of a potential in any chart are unchanged under a constant
shift. In particular the almost complex Hessian uses exactly the same dc. -/
theorem Chart.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u : E → ℝ) (c : ℝ) :
    fderiv ℝ (fun x => u x - c) = fderiv ℝ u ∧
    fderiv ℝ (fderiv ℝ (fun x => u x - c)) = fderiv ℝ (fderiv ℝ u) ∧
    Chart.complexHessian J (fun x => u x - c) = Chart.complexHessian J u := by
  have h : fderiv ℝ (fun x => u x - c) = fderiv ℝ u := funext fun _ => fderiv_sub_const c
  have he : Chart.dc J (fun x => u x - c) = Chart.dc J u := by
    funext x
    simp only [Chart.dc,h]
  exact ⟨h,congrArg (fderiv ℝ) h,by funext x X Y; simp only [Chart.complexHessian, Chart.type11, Chart.ddc, he]⟩

end MAKH
