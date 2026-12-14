module
public import MAKH.RawGauge
public import MAKH.MaxBasePenalty

@[expose] public section
open MeasureTheory Filter Set Topology
namespace MAKH.Profile

/-- The range of the penalty slope is fixed before selecting a centre,
a solution or a maximizing displacement. No continuity at zero is assumed. -/
theorem gauge_slope_window {θ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn θ (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ θ t)
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ ∀ r ∈ Ioc 0 η,
      θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r) := by
  have h₁ := dini_limit_zero hR hm hn hi
  have h₂ := (Real.continuous_exp.tendsto _).comp (gaugeI_zero_limit hR hi).neg
  have hh := ((tendsto_const_nhds (x:=2)).sub h₁).mul h₂
  rw [neg_zero,Real.exp_zero,sub_zero,mul_one] at hh
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r) :=
    (h₁.eventually (ge_mem_nhds one_pos)).and (hh.eventually (le_mem_nhds one_lt_two))
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨min R (δ/2),lt_min hR (half_pos hδ),min_le_left _ _,
    fun r hr => hd ⟨hr.1,hr.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))⟩⟩

end MAKH.Profile
