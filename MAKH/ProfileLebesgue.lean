module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
namespace MAKH.Profile

/-- The interval version used in the exchange of two equal-length subintervals.
No continuity of the bounded measurable representative is assumed. -/
theorem profile_lebesgue_points {H : Type*} [NormedAddCommGroup H] {a b B : ℝ}
    {h : ℝ → H} (hm : AEStronglyMeasurable h (volume.restrict (Icc a b)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), ‖h t‖ ≤ B) :
    ∀ᵐ z : ℝ, z ∈ Ioo a b →
      Tendsto (fun r ↦ ⨍ t in closedBall z r, ‖h t - h z‖) (𝓝[>] 0) (𝓝 0) := by
  have hi : IntegrableOn h (Icc a b) :=
    (integrableOn_const (C:=B) (by simp : volume (Icc a b) ≠ ⊤)).mono' hm hb
  have hh := (hi.integrable_indicator measurableSet_Icc).locallyIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hh 1]
    with z hz hin
  have ht := hz (fun _ : ℝ ↦ z) id (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0) from tendsto_id)
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_closedBall_self (mul_nonneg zero_le_one (le_of_lt hr)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Icc_mem_nhds hin.1 hin.2)
  refine ht.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
  exact setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun t ht' ↦ by
    rw [Set.indicator_of_mem (hsub (closedBall_subset_closedBall (le_of_lt hr) ht')),
      Set.indicator_of_mem (Ioo_subset_Icc_self hin)])
end MAKH.Profile
