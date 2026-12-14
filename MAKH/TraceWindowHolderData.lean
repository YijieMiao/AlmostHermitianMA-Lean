module

public import MAKH.TraceWindowCompletion
public import MAKH.SharpIntrinsicAtlas

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.Frozen

theorem holder_inputs {X : Type*} [MetricSpace X] {B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (F : X → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ B * dist x y ^ α) :
    IsDataModulus F (fun t => B * t ^ α) 1 ∧ HolderWith ⟨B,hB⟩ ⟨α,hα.le⟩ F := by
  let Ω (t : ℝ) := B * t ^ α
  have ho : Continuous Ω := continuous_const.mul (Real.continuous_rpow_const hα.le)
  have hz : Ω 0 = 0 := by simp [Ω, Real.zero_rpow hα.ne']
  refine ⟨⟨one_pos,le_rfl,fun r hr => mul_nonneg hB (Real.rpow_nonneg hr.1 _),?_,hz,?_,
    fun x y _ => hF x y⟩,?_⟩
  · exact fun _ hr _ _ hrs => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1 hrs hα.le) hB
  · have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (ho.tendsto 0)
    rwa [hz] at ht
  · intro x y
    erw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ hα.le,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_rpow, ← dist_nndist, ← dist_nndist, Real.dist_eq]
    exact hF x y

/-- The modulus bound from compactness implies precisely the small
oscillation needed by the exact-exponent argument, including x = y. -/
theorem radius_of_modulus {m : ℝ → ℝ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hm : Monotone m) (hl : Tendsto m (𝓝[>] 0) (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ s ≤ ρ, m s < t := by
  obtain ⟨ρ,hρ,h⟩ := (Eventually.and (Ioo_mem_nhdsGT hr) (hl.eventually (gt_mem_nhds ht))).exists
  exact ⟨ρ,hρ.1,hρ.2,fun s hs => (hm hs).trans_lt h⟩

end MAKH.Frozen
