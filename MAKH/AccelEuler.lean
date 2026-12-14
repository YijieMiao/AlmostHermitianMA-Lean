module
public import MAKH.PairedDrift

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace MAKH.Accel
open MAKH.Paired MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h J : ℝ → E} {ρ B m p q r L : ℝ} {u w : E → ℝ}
  {ψ : ℝ → ℝ} {U : E × E → ℝ}

set_option maxHeartbeats 850000 in
/-- The extra vertical second jet in a change of frame is a legitimate
first-variation test. This derives the Euler identity from the maximum. -/
theorem vertical_first (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h)
    (hj : ContinuousOn J Paired.segment) (hj0 : (∫ z, J z ∂intervalLaw) = 0) :
    (∫ z, fderiv ℝ U (0,h z) (0,J z) ∂intervalLaw) = L*p*pair B h J := by
  obtain ⟨hρ,hh,hb,hm,hr,hs,_,_,hU,hψ,hpos,hp,_,hD⟩ := hd
  let y := fun z => ((0:E),h z)
  let Y := fun z => ((0:E),J z)
  have hy : ContinuousOn y Paired.segment := continuousOn_const.prodMk hh
  have hY : ContinuousOn Y Paired.segment := continuousOn_const.prodMk hj
  have hℓ : 0 < cost intervalLaw id B h := by rw [hs]; positivity
  have hmin := deficit_min hρ hh hb hm hℓ hmax 0 hj hj0
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hρ hb hj (0:E)
  have hc : ∀ b ∈ Icc (-a) a ×ˢ Paired.segment, ContDiffAt ℝ 2 U (affinePath y Y b) := by
    intro b hb
    obtain ⟨hx,hv⟩ := ha' b.1 hb.1
    have he : affinePath y Y b = (b.1 • (0:E),shift h J b.1 b.2) := by
      simp [y,Y,affinePath,shift]
    rw [he]
    exact hU _ hx _ (hv _ hb.2)
  obtain ⟨hi,hi₁,_⟩ := average_hessian hy hY ha hc
  obtain ⟨h0,hc',hr',_⟩ := radius_derivatives hh hj hr hs
  have hψ' : ContDiffAt ℝ 2 ψ (radius B h J 0) := h0.symm ▸ hψ
  have he : deficit m B u w U ψ h 0 J =
      fun t => m * Real.exp (w 0) * ψ (radius B h J t) + u 0 - average U y Y t := by
    ext t
    simp only [deficit,weighted,along,smul_zero,y,Y]
  have hdψ := ((hψ'.differentiableAt (by decide)).hasDerivAt.comp 0
    (hc'.differentiableAt (by decide)).hasDerivAt).const_mul (m*Real.exp (w 0))
  have hder := ((hdψ.add_const (u 0)).sub hi.self_of_nhds.hasDerivAt).deriv
  have h₀ := hmin.deriv_eq_zero
  rw [he] at h₀
  rw [hi₁,h0,hr'] at hder
  have h := hder.symm.trans h₀
  rw [← eq_of_sub_eq_zero h,hp,speed]
  have hD' := congrArg (fun x => x * deriv ψ r / (ψ r * r)) hD
  change m * Real.exp (w 0) * ψ r * deriv ψ r / (ψ r * r) =
    L*r^2 * deriv ψ r / (ψ r * r) at hD'
  field_simp at hD' ⊢
  grind

end MAKH.Accel
