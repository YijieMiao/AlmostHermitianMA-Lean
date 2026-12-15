module
public import Paper.MeanFlux
public import TauCeti.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

variable {z : E} {t : ℝ}

def mean (μ : Measure E) (f : E → ℝ) (z : E) (t : ℝ) :=
  sphereIntegral μ (fun x => f (x + z)) t / μ.toSphere.real univ

lemma area_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < μ.toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ]
  exact mul_pos (by exact_mod_cast Module.finrank_pos)
    (measureReal_ball_pos μ _ zero_lt_one)

lemma mean_hasDerivAt_global (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (z : E) (ht : 0 < t) :
    HasDerivAt (mean μ f z)
      ((∫ y in ball z t, Δ f y ∂μ) /
        (μ.toSphere.real univ * t ^ (Module.finrank ℝ E - 1))) t := by
  let g (x : E) := f (x + z)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.add contDiff_const)
  have hcg : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.addRight z)
  have hh := flux_ball (μ:=μ) hg hcg ht
  rw [show Δ g = _ from TauCeti.laplacian_comp_add_right f z,
      ← TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add] at hh
  rw [← hh,boundary,mul_comm (μ.toSphere.real univ),
      mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]
  exact (sphere_hasDerivAt hg t).div_const _

lemma mean_hasDerivAt (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x) (ht : t ∈ Ioo 0 R) :
    HasDerivAt (mean μ f z)
      ((∫ y in ball z t, Δ f y ∂μ) /
        (μ.toSphere.real univ * t ^ (Module.finrank ℝ E - 1))) t := by
  obtain ⟨g,hg,hc,he⟩ := compact_extension (ht.1.trans ht.2) h
  have he' : EqOn (Δ f) (Δ g) (ball z t) := by
    intro x hx
    rw [TauCeti.laplacian_eq_traceL,TauCeti.laplacian_eq_traceL,
        ((he x (ball_subset_closedBall ((ball_subset_ball ht.2.le) hx))).fderiv (𝕜:=ℝ)).fderiv_eq]
  rw [setIntegral_congr_fun measurableSet_ball he']
  apply (mean_hasDerivAt_global hg hc z ht.1).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  unfold mean sphereIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  have hy : r • (θ:E) + z ∈ closedBall z R := by
    simpa [mem_closedBall,dist_eq_norm,norm_smul,norm_eq_of_mem_sphere θ,abs_of_pos hr.1] using hr.2.le
  exact (he _ hy).eq_of_nhds.symm

lemma sphere_mono (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ ball z R, 0 ≤ Δ f x) :
    MonotoneOn (sphereIntegral μ (fun x => f (x+z))) (Icc 0 R) := by
  have hc : ContinuousOn (fun x => f (x+z)) (closedBall (0:E) R) := by
    intro x hx
    exact ((h _ (by simpa [mem_closedBall,dist_eq_norm] using hx)).continuousAt.comp
      (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hu : ContinuousOn (mean μ f z) (Icc 0 R) :=
    hc.integral_toSphere_smul.div_const _
  have hm : MonotoneOn (mean μ f z) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hu
    · rw [interior_Icc]
      exact fun r hr => (mean_hasDerivAt h hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(mean_hasDerivAt h hr).deriv]
      exact div_nonneg (setIntegral_nonneg measurableSet_ball fun x hx =>
        hp x (ball_subset_ball hr.2.le hx))
        (mul_nonneg (area_pos μ).le (pow_nonneg hr.1.le _))
  exact fun _ hs _ ht hst => (div_le_div_iff_of_pos_right (area_pos μ)).mp (hm hs ht hst)

end MAKH.BT.Radial
