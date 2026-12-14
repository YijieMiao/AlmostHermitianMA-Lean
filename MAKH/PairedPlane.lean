module

public import MAKH.PairedSlice

@[expose] public section

/-!
# Positivity on every pair of test directions

MA §3.2. No entry of the comparison matrix is assumed nonnegative.
In particular the second test can move the base independently of the first.
-/

noncomputable section

open Set MeasureTheory

namespace MAKH.Paired

open Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h H Z : ℝ → E} {ρ B m p q r L : ℝ}
  {u w : E → ℝ} {ψ : ℝ → ℝ} {U : E × E → ℝ}

private theorem hessian_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (X Y : V) (s : ℝ) :
    fderiv ℝ (fderiv ℝ f) x (X + s • Y) (X + s • Y) =
    fderiv ℝ (fderiv ℝ f) x X X + 2*s*fderiv ℝ (fderiv ℝ f) x X Y +
    s^2 * fderiv ℝ (fderiv ℝ f) x Y Y := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    hf.isSymmSndFDerivAt (by simp) Y X]
  ring

theorem endpoint_plane (hh : ContinuousOn h segment)
    (hc : ∀ z ∈ segment, ContDiffAt ℝ 2 U (0,h z)) (X Y : E)
    (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment) (s : ℝ) :
    (∫ z, endpointB U h (X+s • Y) (shift H Z s) z ∂intervalLaw) =
      (∫ z, endpointB U h X H z ∂intervalLaw) +
      2*s*(∫ z, fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (Y,Z z) ∂intervalLaw) +
      s^2*(∫ z, endpointB U h Y Z z ∂intervalLaw) := by
  let M := fun z => fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (Y,Z z)
  have hi : Integrable (endpointB U h X H) intervalLaw :=
    law_int (endpoint_cont hh hc X X hH hH)
  have hj : Integrable M intervalLaw := law_int (endpoint_cont hh hc X Y hH hZ)
  have hk : Integrable (endpointB U h Y Z) intervalLaw :=
    law_int (endpoint_cont hh hc Y Y hZ hZ)
  have hm : Integrable (fun z => endpointB U h X H z + 2*s*M z) intervalLaw :=
    hi.add (hj.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi (hj.const_mul _),
    ← integral_add hm (hk.const_mul _)]
  exact integral_congr_ae (ae_segment.mono fun z hz =>
    hessian_shift (hc z hz) (X,H z) (Y,Z z) s)

variable [CompleteSpace E]

/-- Full mixed derivative of the normalized weight term, with no
restriction on either of the two base variations. -/
def weightCross (B r p q x y : ℝ) (h H Z : ℝ → E) :=
  x*y + p*(x*speed B r h Z + y*speed B r h H) + p*pair B H Z/r^2 +
    (q+p^2-2*p)*speed B r h H*speed B r h Z

theorem weight_plane (hh : ContinuousOn h segment)
    (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment) (B r p q x y s : ℝ) :
    weightForm B r p q (x+s*y) h (shift H Z s) =
    weightForm B r p q x h H + 2*s*weightCross B r p q x y h H Z +
    s^2*weightForm B r p q y h Z := by
  unfold weightForm weightCross speed
  rw [cost_shift hH hZ,pair_shift hh hH hZ]
  ring

/-- Polar form of the actual deficit. -/
def Qcross (B r p q L : ℝ) (u w : E → ℝ) (U : E × E → ℝ)
    (h : ℝ → E) (X Y : E) (H Z : ℝ → E) :=
  L*r^2*(fderiv ℝ (fderiv ℝ w) 0 X Y +
      weightCross B r p q (fderiv ℝ w 0 X) (fderiv ℝ w 0 Y) h H Z) +
    fderiv ℝ (fderiv ℝ u) 0 X Y -
    ∫ z, fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (Y,Z z) ∂intervalLaw

theorem Q_plane (hd : Data m ρ B r p q L u w U ψ h) (X Y : E)
    (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment) (s : ℝ) :
    Q B r p q L u w U h (X+s • Y) (shift H Z s) =
      Q B r p q L u w U h X H + 2*s*Qcross B r p q L u w U h X Y H Z +
      s^2*Q B r p q L u w U h Y Z := by
  have he := endpoint_plane hd.2.1 hd.endpoint X Y hH hZ s
  have hh := hd.2.1
  obtain ⟨_,_,_,_,_,_,hw,hu,_⟩ := hd
  unfold Q Qcross
  rw [he,hessian_shift hw,hessian_shift hu,map_add,map_smul,smul_eq_mul,
    weight_plane hh hH hZ]
  ring

/-- Cauchy–Schwarz for two arbitrary displacement variations, including
degeneracy of either diagonal term. -/
theorem Qcross_sq_le (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h) (X Y : E)
    (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment)
    (hHm : (∫ z, H z ∂intervalLaw) = 0) (hZm : (∫ z, Z z ∂intervalLaw) = 0) :
    Qcross B r p q L u w U h X Y H Z ^ 2 ≤
      Q B r p q L u w U h X H * Q B r p q L u w U h Y Z := by
  apply mixed_variation_sq_le
  intro s
  rw [← Q_plane hd X Y hH hZ]
  exact Q_nonneg hd hmax _ (cont_shift hH hZ s) (mean_shift hH hZ hHm hZm s)

end MAKH.Paired
