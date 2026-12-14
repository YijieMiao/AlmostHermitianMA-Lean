module

public import MAKH.PairedMatrix
public import MAKH.PairedCancel

@[expose] public section

/-!
# Center stationarity and the drift cancellation (MA §3.2)

The first variation is obtained from the same two-sided constrained
maximum as the Hessian. The drift remainder is controlled by subtracting
the entire linear approximation before integrating.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : ℝ → E} {ρ B m p q r L K : ℝ} {u w : E → ℝ}
  {F : E × E → E} {ψ : ℝ → ℝ} {U : E × E → ℝ}

/-- Stationarity at the center in every real direction. -/
theorem center_first (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h) (X : E) :
    (∫ z, fderiv ℝ U (0,h z) (X,0) ∂intervalLaw) - fderiv ℝ u 0 X =
      L*r^2 * fderiv ℝ w 0 X := by
  obtain ⟨hρ,hh,hb,hm,hr,hs,hw,hu,hU,_,_,_,_,hD⟩ := hd
  let H := fun _ : ℝ => (0:E)
  let y := fun z => ((0:E),h z)
  let Y := fun _ : ℝ => (X,(0:E))
  have hy : ContinuousOn y segment := continuousOn_const.prodMk hh
  have hY : ContinuousOn Y segment := continuousOn_const
  have hH : ContinuousOn H segment := continuousOn_const
  have hp : 0 < cost intervalLaw id B h := by rw [hs]; positivity
  have hmin := deficit_min hρ hh hb hm hp hmax X hH (by simp [H])
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hρ hb hH X
  have hc : ∀ b ∈ Icc (-a) a ×ˢ segment, ContDiffAt ℝ 2 U (affinePath y Y b) := by
    intro b hb
    obtain ⟨hx,hv⟩ := ha' b.1 hb.1
    have he : affinePath y Y b = (b.1 • X,shift h H b.1 b.2) := by
      simp [y,Y,H,affinePath,shift]
    rw [he]
    exact hU _ hx _ (hv _ hb.2)
  obtain ⟨hi,hi₁,_⟩ := average_hessian hy hY ha hc
  obtain ⟨hw',hw₁,_⟩ := along_derivatives hw X
  obtain ⟨hu',hu₁,_⟩ := along_derivatives hu X
  have he : deficit m B u w U ψ h X H =
      fun t => m * Real.exp (along w X t) * ψ r + along u X t - average U y Y t := by
    ext t
    have ht : shift h H t = h := by ext; simp [H,shift]
    rw [deficit,weighted,radius,ht,hs,Real.sqrt_sq hr.le]
  have hwD := (((hw'.differentiableAt (by simp)).hasDerivAt.exp.const_mul m).mul_const (ψ r))
  have h := ((hwD.add (hu'.differentiableAt (by simp)).hasDerivAt).sub
    hi.self_of_nhds.hasDerivAt).deriv
  have h₀ := hmin.deriv_eq_zero
  rw [he] at h₀
  rw [hw₁,hu₁,hi₁,show along w X 0 = w 0 by simp [along]] at h
  have hv := h.symm.trans h₀
  rw [← hD]
  dsimp only [y,Y] at hv
  linear_combination -hv

/-- Cancellation of every linear term in h, followed by the variation
of the covector field. This controls the averaged drift and can also
be used for the acceleration. -/
theorem averaged_vector_error {R : ℝ → E} {g : ℝ → E →L[ℝ] ℝ}
    (hh : ContinuousOn h segment) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hR : ContinuousOn R segment) (hg : ContinuousOn g segment)
    (T : E →L[ℝ] E) (l : E →L[ℝ] ℝ) {α β δ : ℝ}
    (hδ : 0 ≤ δ) (h₁ : ∀ z ∈ segment, ‖R z - T (h z)‖ ≤ α)
    (h₂ : ∀ z ∈ segment, ‖R z‖ ≤ β) (h₃ : ∀ z ∈ segment, ‖g z - l‖ ≤ δ) :
    |∫ z, g z (R z) ∂intervalLaw| ≤ ‖l‖*α + δ*β := by
  have h₄ : ContinuousOn (fun z => l (T (h z))) segment :=
    l.continuous.comp_continuousOn (T.continuous.comp_continuousOn hh)
  have hz : (∫ z, l (T (h z)) ∂intervalLaw) = 0 := by
    have hi : Integrable (fun z => T (h z)) intervalLaw := law_int (T.continuous.comp_continuousOn hh)
    rw [l.integral_comp_comm hi,T.integral_comp_comm (law_int hh),hm,map_zero,map_zero]
  have he : ∀ᵐ z ∂intervalLaw, ‖g z (R z) - l (T (h z))‖ ≤ ‖l‖*α + δ*β := by
    refine ae_segment.mono fun z hz => ?_
    rw [show g z (R z) - l (T (h z)) =
          l (R z - T (h z)) + (g z - l) (R z) by rw [map_sub,sub_apply]; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h₁ z hz) (norm_nonneg l))
    · exact ((g z - l).le_opNorm _).trans (mul_le_mul (h₃ z hz) (h₂ z hz) (norm_nonneg _) hδ)
  have hv := norm_integral_le_of_norm_le_const (μ := intervalLaw) he
  rw [integral_sub (law_int (hg.clm_apply hR)) (law_int h₄),hz,sub_zero,Real.norm_eq_abs] at hv
  simpa using hv


/-- The complete first-order comparison at a drift vector X. W is the
endpoint drift in the fixed coordinates. Uniform geometry is used only
through the pointwise estimates for W−DF(X,0) and its linear remainder. -/
theorem drift_remainder (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h) (hn : NormalEndpoint F ρ K)
    (hu : ∀ z ∈ segment, ContDiffAt ℝ 2 u (h z)) (X : E)
    (W : ℝ → E) (hw : ContinuousOn W segment) (T : E →L[ℝ] E)
    {α β δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ∀ z ∈ segment, ‖W z - fderiv ℝ F (0,h z) (X,0) - T (h z)‖ ≤ α)
    (h₂ : ∀ z ∈ segment, ‖W z - fderiv ℝ F (0,h z) (X,0)‖ ≤ β)
    (h₃ : ∀ z ∈ segment, ‖fderiv ℝ u (h z) - fderiv ℝ u 0‖ ≤ δ) :
    |(∫ z, fderiv ℝ u (h z) (W z) ∂intervalLaw) - fderiv ℝ u 0 X -
      L*r^2 * fderiv ℝ w 0 X| ≤ ‖fderiv ℝ u 0‖*α + δ*β := by
  have hh := hd.2.1
  have hv (z) (hz : z ∈ segment) := (hd.2.2.1 z hz).trans_lt (half_lt_self hd.1)
  let y := fun z => ((0:E),h z)
  let g := fun z => fderiv ℝ u (h z)
  let V := fun z => fderiv ℝ F (y z) (X,0)
  have hy : ContinuousOn y segment := continuousOn_const.prodMk hh
  have hF (z) (hz : z ∈ segment) : ContDiffAt ℝ 3 F (y z) :=
    (hn.2.2.2 _ (by simpa [y] using hv z hz)).1
  have hV : ContinuousOn V segment := by
    have hf : ContinuousOn (fderiv ℝ F ∘ y) segment := fun z hz =>
      ((hF z hz).fderiv_right (m := 2) le_rfl).continuousAt.comp_continuousWithinAt (hy z hz)
    exact hf.clm_apply continuousOn_const
  have hg : ContinuousOn g segment := fun z hz =>
    ((hu z hz).fderiv_right (m := 1) le_rfl).continuousAt.comp_continuousWithinAt (hh z hz)
  have he : (∫ z, fderiv ℝ (u ∘ F) (0,h z) (X,0) ∂intervalLaw) =
      ∫ z, g z (V z) ∂intervalLaw := by
    refine integral_congr_ae (ae_segment.mono fun z hz => ?_)
    have heq : F (y z) = h z := hn.1 _ (hv z hz)
    have hdu : DifferentiableAt ℝ u (F (y z)) := by
      rw [heq]
      exact (hu z hz).differentiableAt (by simp)
    change fderiv ℝ (u ∘ F) (y z) (X,0) = _
    rw [fderiv_comp (y z) hdu ((hF z hz).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,heq]
  have hb := averaged_vector_error hh hd.2.2.2.1 (hw.sub hV) hg T
    (fderiv ℝ u 0) hδ h₁ h₂ h₃
  simp only [Pi.sub_apply,map_sub] at hb
  rw [integral_sub (law_int (hg.clm_apply hw)) (law_int (hg.clm_apply hV))] at hb
  rw [← center_first hd hmax X,he,sub_sub_sub_cancel_right]
  exact hb

end MAKH.Paired
