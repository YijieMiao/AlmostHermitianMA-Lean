module
public import MAKH.ViscKernel

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Asymptotics
open scoped Convolution ContDiff
namespace MAKH.Regularize

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [HasContDiffBump E] {f : E → ℝ} {x : E} {r : ℝ}

def kernelBound (μ : Measure E) := ∫ y, ‖iteratedFDeriv ℝ 2 ((bump E).normed μ) y‖ ∂μ

theorem scaled_bound (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f) (hr : 0 < r)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ z : E, ‖z‖ < 2 → |f (x+r • z)| ≤ b*r^2) :
    ‖Jet.d2 (avg μ f r) x‖ ≤ b * kernelBound μ := by
  let a := b*r^2
  let u := fun z : E => max (-a) (min a (f (x + r • z)))
  have hu : Continuous u := by unfold u;fun_prop
  have ha : 0 ≤ a := by unfold a;positivity
  have hm : ∀ z, ‖u z‖ ≤ a := by
    intro z
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (neg_le_self ha) (min_le_left _ _)⟩
  let φ := (bump E).normed μ
  let g := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have he : (fun y ↦ avg μ f r (x + r • y)) =ᶠ[𝓝 (0:E)] g := by
    filter_upwards [ball_mem_nhds (0:E) one_pos] with y hy
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change φ z * f (x+r • y - r • z) = φ z * u (y-z)
    by_cases hz : φ z = 0
    · simp [hz]
    have hn := h (y-z) (by linarith [norm_sub_le y z,mem_ball_zero_iff.mp hy,mem_bump hz])
    have hmax := abs_le.mp hn
    simp only [u,smul_sub,← add_sub_assoc] at *
    rw [min_eq_right hmax.2,max_eq_right hmax.1]
  have ht : r^2 • Jet.d2 (avg μ f r) x = Jet.d2 g 0 := by
    simpa only [Frozen.shifted_d2,smul_zero,add_zero] using
      (show Jet.d2 (fun y ↦ avg μ f r (x + r • y)) 0 = Jet.d2 g 0 from
        he.fderiv.fderiv_eq)
  have hc := (bump E).hasCompactSupport_normed.norm_iteratedFDeriv_convolution_left_le
    ((bump E).contDiff_normed (μ:=μ) (n:=2)) (n:=2) (by simp) (hu.locallyIntegrable (μ:=μ)) hm 0
  have hd : ‖Jet.d2 g 0‖ ≤ a * kernelBound μ := by
    rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hc
    exact hc
  have hs (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u : Y) : ‖r^2 • u‖ = ‖r^2‖ * ‖u‖ := norm_smul _ _
  rw [← ht,hs (E →L[ℝ] E →L[ℝ] ℝ),Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r^2)] at hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  exact hd.trans_eq (by unfold a;ring)

theorem d2_of_expansion (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f)
    {c : ℝ} {L : E →L[ℝ] ℝ} {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : ∀ v w, A v w = A w v)
    (he : (f - Jet.poly x c L A) =o[𝓝 x] fun y => ‖y-x‖^2) :
    Tendsto (fun r => Jet.d2 (avg μ f r) x) (𝓝[>] 0) (𝓝 A) := by
  let P := Jet.poly x c L A
  have hp : Continuous P := by unfold P Jet.poly;fun_prop
  have hK : 0 ≤ kernelBound μ := integral_nonneg fun z => norm_nonneg _
  refine (Metric.tendsto_nhds (a:=A)).mpr ?_
  intro ε hε
  let b := ε / (kernelBound μ + 1)
  have hb : 0 < b := by unfold b;positivity
  have he' := he.bound (show 0 < b/4 by positivity)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ/2 by positivity)] with r hr
  have h0 := hr.1
  have h := scaled_bound μ (hf.sub hp) h0 (x:=x) hb.le (by
    intro z hz
    have hn : ‖x+r • z-x‖ < 2*r := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h0,mul_comm]
      exact mul_lt_mul_of_pos_right hz h0
    have H := hd (y:=x+r • z) (by rw [dist_eq_norm];linarith [hr.2])
    rw [Real.norm_of_nonneg (sq_nonneg ‖x+r • z-x‖),Real.norm_eq_abs] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      hn.le 2) (by positivity : 0 ≤ b/4)).trans_eq (by ring)))
  rw [avg_sub hf hp] at h
  have hk := Frozen.remainder_hessian (s:=1) one_pos (avg μ f r) (avg μ P r) x
    ((avg_smooth μ hf h0).of_le (by simp) |>.contDiffAt)
    ((avg_smooth μ hp h0).of_le (by simp) |>.contDiffAt)
  simp only [one_smul,one_pow,div_one] at hk
  have hpoly : Jet.d2 (avg μ P r) x = A := by
    obtain ⟨a,ha⟩ := avg_poly (μ:=μ) x c L A r
    unfold P Jet.d2
    rw [ha,show fderiv ℝ (fun z => Jet.poly x c L A z + a) = fderiv ℝ (Jet.poly x c L A) from
      funext fun z => fderiv_add_const a,Jet.poly_hessian x c L A hA]
  change Jet.d2 (avg μ f r - avg μ P r) x = Jet.d2 (avg μ f r) x - Jet.d2 (avg μ P r) x at hk
  rw [hk,hpoly] at h
  have hd2 (Y : Type u) [NormedAddCommGroup Y] (u v : Y) : dist u v = ‖u-v‖ := dist_eq_norm _ _
  rw [hd2 (E →L[ℝ] E →L[ℝ] ℝ)]
  refine h.trans_lt ?_
  have hh : b*(kernelBound μ+1) = ε := div_mul_cancel₀ ε (by positivity)
  linarith

end MAKH.Regularize
