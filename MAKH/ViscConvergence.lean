module
public import MAKH.ViscKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section
noncomputable section
open MeasureTheory Measure Metric Filter Topology Set
open scoped ENNReal
namespace MAKH.Regularize

theorem bounded_eLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {F : ℝ → E → ℝ} {f : E → ℝ} (hf : AEStronglyMeasurable f μ)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), Measurable (F t))
    {C : ℝ} (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, |F t x| ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun t => eLpNorm (F t) p μ) (𝓝[>] 0) (𝓝 (eLpNorm f p μ)) := by
  let W := fun u : ℝ => ‖u‖ₑ ^ p.toReal
  have hw : Continuous W := ENNReal.continuous_rpow_const.comp continuous_eNorm
  have h : Tendsto (fun t => ∫⁻ x, W (F t x) ∂μ) (𝓝[>] 0) (𝓝 (∫⁻ x, W (f x) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => W C) ?_ ?_ ?_ ?_
    · filter_upwards [hm] with t h using hw.measurable.comp h
    · filter_upwards [hb] with t h
      filter_upwards [h] with x hx
      exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (by
        simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self _))) ENNReal.toReal_nonneg
    · rw [lintegral_const]
      unfold W
      finiteness
    · filter_upwards [ht] with x hx using (hw.tendsto _).comp hx
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hf]
  refine ((ENNReal.continuous_rpow_const (y:=1 / p.toReal) |>.tendsto _).comp h).congr' ?_
  filter_upwards [hm] with t htm
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' htm.aestronglyMeasurable).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

theorem avg_limit (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f) (x : E) :
    Tendsto (fun t => avg μ f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=x)) (ε/2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have h (z : E) (hz : ‖z‖ < 1) : |f (x-t • z)-f x| < ε/2 := by
    rw [← Real.dist_eq]
    apply hd
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
       abs_of_pos ht.1]
    exact (mul_lt_of_lt_one_right ht.1 hz).trans ht.2
  have h1 := avg_mono (μ:=μ) (x:=x) (r:=t) (continuous_const (y:=f x-ε/2)) hf
    (fun z hz => by linarith [(abs_lt.mp (h z hz)).1])
  have h2 := avg_mono (μ:=μ) (x:=x) (r:=t) hf (continuous_const (y:=f x+ε/2))
    (fun z hz => by linarith [(abs_lt.mp (h z hz)).2])
  rw [avg_const] at h1 h2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end MAKH.Regularize
