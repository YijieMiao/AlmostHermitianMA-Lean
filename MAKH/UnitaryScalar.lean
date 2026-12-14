module

public import MAKH.MaxBasePairs

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scalar_nabla_chart {g : E → E →L[ℝ] E →L[ℝ] ℝ} {s : Set E} (hg : Chart.IsChartMetric s g)
    {j : E → E →L[ℝ] E} {z X Y : ℝ → E} {t : ℝ} {v : E} (hz : z t ∈ s)
    (hj : DifferentiableAt ℝ j (z t)) (hγ : HasDerivAt z v t)
    (hX : HasDerivAt X (-(Chart.christoffel g (z t) v (X t))) t)
    (hY : HasDerivAt Y (-(Chart.christoffel g (z t) v (Y t))) t) :
    HasDerivAt (fun u => g (z u) (j (z u) (X u)) (Y u))
      (g (z t) (Chart.covJ (Chart.christoffel g (z t)) j (z t) v (X t)) (Y t)) t := by
  have h₁ := ((hg.smoothAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  have h₂ := hj.hasFDerivAt.comp_hasDerivAt t hγ
  convert ((h₁.clm_apply (h₂.clm_apply hX)).clm_apply hY) using 1
  · rfl
  simp only [Function.comp_apply,Chart.covJ,map_add,map_sub,map_neg,add_apply,
    sub_apply,neg_apply,hg.compatible hz]
  ring

end MAKH.GeoPath

