module
public import Paper.MeanKernel

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

open ContinuousLinearMap
open scoped Convolution
namespace Kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Kernel μ)
    {z : E} {e : ℝ}


local instance jetNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

local instance jetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

def scaled (e : ℝ) (y : E) := (e ^ Module.finrank ℝ E)⁻¹ * k.q ‖e⁻¹ • y‖

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem scaled_smooth : ContDiff ℝ ∞ (k.scaled e) :=
  contDiff_const.mul (k.smooth.comp (contDiff_const.smul contDiff_id))

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem scaled_support (he : 0 < e) : HasCompactSupport (k.scaled e) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) e)
  intro x hx
  unfold scaled
  rw [k.cut,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),le_inv_mul_iff₀ he,mul_one]
  exact le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)

theorem convolution (g : E → F) (he : 0 < e) :
    k.mollify g e = (k.scaled e ⋆[lsmul ℝ ℝ, μ] g) := by
  funext z
  have hh := μ.integral_comp_smul_of_nonneg
    (fun y : E => k.q ‖e⁻¹ • y‖ • g (z-y)) e (hR:=he.le)
  simp_rw [inv_smul_smul₀ he.ne',← integral_smul,smul_smul] at hh
  exact hh

theorem mollify_smooth (hf : Continuous f) (he : 0 < e) : ContDiff ℝ ∞ (k.mollify f e) := by
  rw [k.convolution f he]
  exact (k.scaled_support he).contDiff_convolution_left _ k.scaled_smooth hf.locallyIntegrable

theorem derivative {g : E → F} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (he : 0 < e) :
    fderiv ℝ (k.mollify g e) = k.mollify (fderiv ℝ g) e := by
  rw [k.convolution g he,k.convolution _ he]
  funext z
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    k.scaled_smooth.continuous.locallyIntegrable hg z).fderiv

theorem hessian (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (he : 0 < e) :
    Jet.d2 (k.mollify f e) = k.mollify (Jet.d2 f) e := by
  unfold Jet.d2
  rw [k.derivative (hf.of_le (by decide)) hc he,k.derivative
      (hf.fderiv_right (m:=1) le_rfl) (hc.fderiv ℝ) he]

theorem integrable {g : E → F} (hg : Continuous g) (e : ℝ) (z : E) :
    Integrable (fun x => k.q ‖x‖ • g (z - e • x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact k.smooth.continuous.smul (hg.comp (continuous_const.sub
      (continuous_const.smul continuous_id)))
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) 1)
  intro x hx
  rw [k.cut _ (le_of_not_ge fun hh => hx (mem_closedBall_zero_iff.mpr hh)),zero_smul]

theorem levi (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (he : 0 < e)
    (J : E →L[ℝ] E) (z X : E) :
    Jet.d2 (k.mollify f e) z X X + Jet.d2 (k.mollify f e) z (J X) (J X) =
      ∫ y, k.q ‖y‖ * (Jet.d2 f (z - e • y) X X + Jet.d2 f (z - e • y) (J X) (J X)) ∂μ := by
  have h₂ : Continuous (Jet.d2 f) :=
    (hf.fderiv_right (m:=1) le_rfl).continuous_fderiv one_ne_zero
  have hi := k.integrable h₂ e z
  let A : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ X).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) X) +
    (ContinuousLinearMap.apply ℝ ℝ (J X)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (J X))
  rw [k.hessian hf hc he]
  change A (k.mollify (Jet.d2 f) e z) = _
  unfold mollify
  rw [← A.integral_comp_comm hi]
  simp_rw [map_smul]
  rfl

theorem levi_nonneg (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (he : 0 < e)
    (J : E →L[ℝ] E)
    (hp : ∀ y ∈ closedBall z e, ∀ X, 0 ≤ Jet.d2 f y X X + Jet.d2 f y (J X) (J X))
    (X : E) : 0 ≤ Jet.d2 (k.mollify f e) z X X + Jet.d2 (k.mollify f e) z (J X) (J X) := by
  rw [k.levi hf hc he J]
  apply integral_nonneg
  intro y
  by_cases hy : ‖y‖ ≤ 1
  · exact mul_nonneg (k.nonneg _) (hp _ (shift_mem ⟨he.le,le_rfl⟩
      (mem_closedBall_zero_iff.mpr hy)) X)
  simp [k.cut _ (le_of_not_ge hy),zero_mul]

end Kernel
end MAKH.BT.Radial
