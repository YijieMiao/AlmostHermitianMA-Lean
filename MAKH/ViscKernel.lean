module
public import MAKH.EKInterior
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Calculus.ContDiff.Convolution

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set
open scoped Convolution ContDiff

namespace MAKH.Regularize
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f g : E → ℝ} {x : E} {r : ℝ}

def bump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0:E) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

variable [HasContDiffBump E]

def avg (μ : Measure E) (f : E → ℝ) (r : ℝ) (x : E) :=
  ∫ z, (bump E).normed μ z * f (x - r • z) ∂μ

theorem avg_integrable (hf : Continuous f) (r : ℝ) (x : E) :
    Integrable (fun z ↦ (bump E).normed μ z * f (x - r • z)) μ :=
  ((bump E).continuous_normed.mul (hf.comp
    (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    ((bump E).hasCompactSupport_normed.mul_right (f' := fun z => f (x-r • z)))

theorem mem_bump {z : E} (hz : (bump E).normed μ z ≠ 0) : ‖z‖ < 1 := by
  have h : z ∈ Function.support ((bump E).normed μ) := hz
  rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at h
  exact h

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg μ (f-g) r = avg μ f r - avg μ g r := by
  ext y
  simp only [avg,Pi.sub_apply,mul_sub]
  exact integral_sub (avg_integrable hf _ _) (avg_integrable hg _ _)

theorem avg_const (c : ℝ) (r : ℝ) (x : E) : avg μ (fun _ ↦ c) r x = c := by
  rw [avg,integral_mul_const,(bump E).integral_normed,one_mul]

theorem avg_mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : E, ‖z‖ < 1 → f (x - r • z) ≤ g (x - r • z)) :
    avg μ f r x ≤ avg μ g r x := by
  refine integral_mono (avg_integrable hf _ _) (avg_integrable hg _ _) ?_
  intro z
  by_cases hz : (bump E).normed μ z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h z (mem_bump hz)) ((bump E).nonneg_normed z)

theorem avg_smooth (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f) (hr : 0 < r) :
    ContDiff ℝ ∞ (avg μ f r) := by
  let a := fun z : E => f (r • z)
  have hc : Continuous a := by unfold a;fun_prop
  have h := (bump E).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((bump E).contDiff_normed (μ:=μ) (n:=⊤)) (hc.locallyIntegrable (μ:=μ))
  convert h.comp ((contDiff_const (c:=r⁻¹)).smul (contDiff_id (E:=E))) using 1
  ext y
  change _ = ∫ z, (bump E).normed μ z * f (r • (r⁻¹ • y - z)) ∂μ
  simp only [avg,smul_sub,smul_inv_smul₀ hr.ne']

theorem avg_even (_hf : Continuous f) (r : ℝ) (x : E) :
    avg μ f r x = ∫ z, (bump E).normed μ z * f (x+r • z) ∂μ := by
  rw [avg,← integral_neg_eq_self]
  simp only [ContDiffBump.normed_neg,smul_neg,sub_neg_eq_add]

theorem avg_poly (p : E) (c : ℝ) (L : E →L[ℝ] ℝ)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) :
    ∃ b : ℝ, avg μ (Jet.poly p c L A) r = fun x => Jet.poly p c L A x + b := by
  let P := Jet.poly p c L A
  have hc : Continuous P := by unfold P Jet.poly;fun_prop
  refine ⟨(∫ z, (bump E).normed μ z * (r^2 * A z z) ∂μ)/2,?_⟩
  funext x
  have hsub : (∫ z, (bump E).normed μ z * (r^2 * A z z) ∂μ) =
      avg μ P r x + avg μ P r x - 2*P x := by
    have ha : Integrable (fun z => (bump E).normed μ z * P (x+r • z)) μ := by
      simpa only [neg_smul,sub_neg_eq_add] using avg_integrable (μ:=μ) hc (-r) x
    have hk : Integrable ((bump E).normed μ) μ := (bump E).continuous_normed.integrable_of_hasCompactSupport
      ((bump E).hasCompactSupport_normed (μ:=μ))
    conv_rhs =>
      lhs
      lhs
      rw [avg_even hc]
    rw [avg,← integral_add ha (avg_integrable hc r x)]
    have h2 : (2*P x) = ∫ z, (bump E).normed μ z * (2*P x) ∂μ := by
      rw [integral_mul_const,(bump E).integral_normed,one_mul]
    erw [h2,← integral_sub (ha.add (avg_integrable hc r x)) (hk.mul_const (2*P x))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply,P]
    rw [←Jet.poly_centered p c L A x z r,mul_sub,mul_add]
  change avg μ P r x = P x + _
  rw [hsub]
  ring

end MAKH.Regularize
