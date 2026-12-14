module

public import MAKH.BTLineLaplacian
public import MAKH.BTLineFubini

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

set_option maxHeartbeats 550000

private def unitAngle (b : sphere (0:ℂ) 1) : Circle := ⟨b.1,b.2⟩

private theorem angular_lower {f : Circle → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ a : Circle, (volume : Measure ℂ).toSphere.real univ * c ≤
      ∫ b : sphere (0 : ℂ) 1, f (unitAngle b * a) ∂(volume : Measure ℂ).toSphere) :
    c ≤ ∫ a, f a ∂angular := by
  let μ := (volume:Measure ℂ).toSphere
  have hu : Continuous unitAngle := continuous_id
  have hc : Continuous (fun p : Circle × sphere (0:ℂ) 1 => f (unitAngle p.2 * p.1)) :=
    hf.comp ((hu.comp continuous_snd).mul continuous_fst)
  have hi : Integrable (fun p : Circle × sphere (0:ℂ) 1 => f (unitAngle p.2 * p.1))
      (angular.prod μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : NeZero μ := ⟨(volume:Measure ℂ).toSphere_ne_zero⟩
  have hl := integral_mono (integrable_const (μ.real univ * c)) hi.integral_prod_left h
  change (∫ _ : Circle, μ.real univ * c ∂angular) ≤
    ∫ a : Circle, ∫ b, f (unitAngle b * a) ∂μ ∂angular at hl
  rw [integral_const,probReal_univ,one_smul,integral_integral_swap hi] at hl
  simp only [integral_mul_left_eq_self,integral_const,smul_eq_mul] at hl
  exact (mul_le_mul_iff_right₀ (measureReal_univ_pos (μ:=μ))).mp hl

/-- The real Laplacian estimate on each disk implies the circular
submean inequality for the normalized Haar probability. Rotating the
parameter before averaging avoids an implicit identification of measures. -/
theorem SmoothPSH.line_submean {K : Set E} (hu : SmoothPSH J u K)
    (hJ : ∀ X, J (J X) = -X) : LineSubmean J u K := by
  intro x X h
  have hc : Continuous (fun a : Circle => x + spin J a X) :=
    continuous_const.add ((spin_continuous J).comp (continuous_const.prodMk continuous_id))
  have hc' : Continuous (fun a : Circle => u (x + spin J a X)) :=
    continuous_iff_continuousAt.mpr fun a =>
      (hu _ (h a a.norm_coe.le)).1.continuousAt.comp (f:=fun a : Circle => x + spin J a X) hc.continuousAt
  apply angular_lower hc'
  intro a
  have hm (b : ℂ) (hb : ‖b‖ ≤ 1) : x + spin J b (spin J a X) ∈ K := by
    rw [← spin_mul hJ]
    exact h _ (by rw [norm_mul,a.norm_coe,mul_one]; exact hb)
  apply (smooth_psh_sphere hu x (spin J a X) hm).trans_eq
  apply integral_congr_ae
  filter_upwards with b
  change u (x + spin J (b:ℂ) (spin J a X)) = u (x + spin J (↑(unitAngle b * a)) X)
  rw [Circle.coe_mul,spin_mul hJ]
  rfl

/-- Pass to a bounded decreasing limit without continuity or uniform
convergence of the limiting function. -/
theorem DecreasingPSH.line_submean (hp : DecreasingPSH J z R u)
    (hJ : ∀ X, J (J X) = -X) [FiniteDimensional ℝ E]
    (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B) :
    LineSubmean J u (closedBall z R) := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨C,hC⟩ := hw.uniform_bound hb
  intro x X h
  let f := fun a : Circle => x + spin J a X
  have hf : Continuous f :=
    continuous_const.add ((spin_continuous J).comp (continuous_const.prodMk continuous_id))
  have hi (a : Circle) : f a ∈ closedBall z R := h a a.norm_coe.le
  have hc (n : ℕ) : Continuous (fun a : Circle => w n (f a)) :=
    continuous_iff_continuousAt.mpr fun a =>
      (hw.1 n _ (hi a)).1.continuousAt.comp hf.continuousAt
  have ht : Tendsto (fun n => ∫ a, w n (f a) ∂angular) atTop
      (𝓝 (∫ a, u (f a) ∂angular)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hc n).aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hC n _ (hi a)))
      (Eventually.of_forall fun a => hw.2.2 _ (hi a))
  have hx : x ∈ closedBall z R := by simpa [spin] using h 0 (by simp)
  exact le_of_tendsto_of_tendsto (hw.2.2 _ hx) ht
    (Eventually.of_forall fun n => (hw.1 n).line_submean hJ x X h)

end MAKH.BT
