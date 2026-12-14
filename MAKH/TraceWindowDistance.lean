module

public import MAKH.MollifyMetric
public import MAKH.AlmostChange

@[expose] public section
noncomputable section
open Bundle Filter Set Metric MAKH.AH
open scoped ContDiff Manifold Topology

namespace MAKH.Frozen
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Compare pairs of points around any point of a chart target. It is
important that the chart centre p can differ from the point under study. -/
theorem local_chart_distance (p : M) (z₀ : E)
    (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    ∃ L : ℝ, 0 < L ∧ ∃ V ∈ 𝓝 z₀, ∀ u ∈ V, ∀ v ∈ V,
      dist ((extChartAt 𝓘(ℝ,E) p).symm u) ((extChartAt 𝓘(ℝ,E) p).symm v) ≤ L * dist u v := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z₀
  have hq := mem_chart_source E q
  let f := changeChart E p q
  have hs : ContDiffAt ℝ 1 f z₀ := (change_smooth p q hz₀ hq).of_le (by simp)
  obtain ⟨A,V,hV,hA⟩ := hs.exists_lipschitzOnWith
  obtain ⟨B,hB,_,U,hU,hd⟩ := Mollify.riemannian_chart_distance (E := E) q
  have hU' : U ∈ 𝓝 (f z₀) := hU
  have he : ∀ᶠ z in 𝓝 z₀, (chartAt E q).symm (f z) = (extChartAt 𝓘(ℝ,E) p).symm z :=
    change_inverse p q hz₀ hq
  have hB' := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B*A+1,by positivity,_,inter_mem (inter_mem hV
    (hs.continuousAt.preimage_mem_nhds hU')) he,?_⟩
  rintro u ⟨⟨hu,hu'⟩,heu⟩ v ⟨⟨hv,hv'⟩,hev⟩
  rw [← heu, ← hev]
  apply (hd _ hu' _ hv').trans
  apply (mul_le_mul_of_nonneg_left (hA.dist_le_mul u hu v hv) hB'.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg

end MAKH.Frozen
