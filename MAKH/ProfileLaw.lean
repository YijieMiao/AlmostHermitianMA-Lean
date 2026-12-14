module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The actual interval law used for MA §3.1, including its endpoints. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MAKH.Profile

/-- Normalized Lebesgue measure on the closed interval, viewed as a law on ℝ. -/
def intervalLaw : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

instance intervalLaw_probability : IsProbabilityMeasure intervalLaw where
  measure_univ := by
    rw [intervalLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc]
    norm_num [ENNReal.inv_mul_cancel]

theorem integral_intervalLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ t, f t ∂intervalLaw) = (2 : ℝ)⁻¹ • ∫ t in (-1 : ℝ)..1, f t := by
  rw [intervalLaw, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  norm_num

theorem intervalLaw_support : intervalLaw.support = Icc (-1 : ℝ) 1 := by
  let ν := (volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)
  have he : intervalLaw.support = ν.support := by
    ext x
    rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    change (∀ s ∈ _, 0 < ((2 : ℝ≥0∞)⁻¹ • ν) s) ↔ _
    simp only [smul_apply, smul_eq_mul, pos_iff_ne_zero, ne_eq, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or]
  rw [he]
  refine Subset.antisymm ?_ ?_
  · exact Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc)
  · have hi := Measure.interior_inter_support (μ := volume) (s := Icc (-1 : ℝ) 1)
    rw [interior_Icc, Measure.support_eq_univ, inter_univ] at hi
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact closure_minimal hi Measure.isClosed_support

theorem intervalLaw_bound : ∀ᵐ x ∂intervalLaw, |x| ≤ 1 := by
  have hx : ∀ᵐ x ∂intervalLaw, x ∈ intervalLaw.support := Measure.support_mem_ae
  rw [intervalLaw_support] at hx
  exact hx.mono fun _ h => abs_le.mpr h

theorem intervalLaw_memLp : MemLp (fun x : ℝ => x) 2 intervalLaw :=
  MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using intervalLaw_bound)

theorem intervalLaw_mean : (∫ x, x ∂intervalLaw) = 0 := by
  rw [integral_intervalLaw, integral_id]
  norm_num

theorem intervalLaw_second : (∫ x, x ^ 2 ∂intervalLaw) = 1/3 := by
  rw [integral_intervalLaw, integral_pow]
  norm_num

end MAKH.Profile
