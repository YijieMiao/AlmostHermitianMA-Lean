module

public import MAKH.BTWeakEquation
public import MAKH.MollifyKernel


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory Function ContinuousLinearMap
open scoped Convolution
variable [FiniteDimensional ℝ E] {z : E} {R : ℝ} {u : E → ℝ}

theorem compact_extension (hR : 0 < R) (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ x ∈ closedBall z R, g =ᶠ[𝓝 x] u := by
  let U := {x | ContDiffAt ℝ 2 u x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 u x from hx).eventually (by simp)
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall z R).exists_cthickening_subset_open ho
    (show closedBall z R ⊆ U from fun x hx => h x hx)
  rw [cthickening_closedBall hδ.le hR.le] at hs
  let b : ContDiffBump z := ⟨δ/2+R,δ+R,by positivity,by linarith⟩
  refine ⟨fun x => b x * u x,contDiff_iff_contDiffAt.mpr ?_,
    b.hasCompactSupport.mul_right (f':=u),?_⟩
  · intro x
    by_cases hx : x ∈ closedBall z (δ+R)
    · exact b.contDiffAt.mul (hs hx)
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    rw [b.zero_of_le_dist (le_of_not_ge fun hh => hy (mem_closedBall.mpr hh)),zero_mul]
  · intro x hx
    have hi : x ∈ ball z b.rIn :=
      mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (show R < δ/2+R by linarith))
    filter_upwards [b.eventuallyEq_one_of_mem_ball hi] with y hy
    rw [hy,Pi.one_apply,one_mul]

variable [MeasurableSpace E] [BorelSpace E]

local instance jetNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

local instance jetSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

/-- Differentiating the convolution twice on the compactly supported
factor gives the convolution of its actual bilinear Hessian. -/
theorem mollify_hessian (g : E → ℝ) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (b : ContDiffBump (0 : E)) :
    Jet.d2 (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) =
      b.normed volume ⋆[lsmul ℝ ℝ (E:=E →L[ℝ] E →L[ℝ] ℝ), volume] Jet.d2 g := by
  have hi : LocallyIntegrable (b.normed volume) volume := b.continuous_normed.locallyIntegrable
  have h₁ : fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) =
      b.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g := by
    funext x
    exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi (hg.of_le (by decide)) x).fderiv
  have hs : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  unfold Jet.d2
  rw [h₁]
  funext x
  exact ((hc.fderiv ℝ).hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi hs x).fderiv

/-- Uniform smooth approximation in value and Hessian on the full
closed ball, without any initial extension of u among the data. -/
theorem approximate_hessian (hR : 0 < R) (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ ∀ x ∈ closedBall z R,
      |f x - u x| ≤ ε ∧ ‖Jet.d2 f x - Jet.d2 u x‖ ≤ ε := by
  obtain ⟨g,hg,hc,he⟩ := compact_extension hR h
  have h₁ : Continuous (Jet.d2 g) :=
    (hg.fderiv_right (m:=1) le_rfl).continuous_fderiv one_ne_zero
  have h₂ := (hc.fderiv ℝ).fderiv ℝ
  obtain ⟨a,ha,h₃⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hg.continuous) ε hε
  obtain ⟨d,hd,h₄⟩ := (Metric.uniformContinuous_iff (f:=Jet.d2 g)).mp
    (h₂.uniformContinuous_of_continuous h₁) ε hε
  have hp := lt_min ha hd
  let b : ContDiffBump (0 : E) := ⟨min a d/2, min a d, half_pos hp,half_lt_self hp⟩
  refine ⟨b.normed volume ⋆[lsmul ℝ ℝ, volume] g,
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      hg.continuous.locallyIntegrable,fun x hx => ?_⟩
  have hh : Jet.d2 g x = Jet.d2 u x := ((he x hx).fderiv (𝕜:=ℝ)).fderiv_eq
  rw [← (he x hx).eq_of_nhds,← hh,mollify_hessian g hg hc,← Real.norm_eq_abs,
    ← dist_eq_norm,← dist_eq_norm]
  constructor
  · apply b.dist_normed_convolution_le hg.continuous.aestronglyMeasurable
    exact fun y hy => (h₃ ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  · apply b.dist_normed_convolution_le h₁.aestronglyMeasurable
    exact fun y hy => (h₄ ((mem_ball.mp hy).trans_le (min_le_right _ _))).le

end MAKH.BT
