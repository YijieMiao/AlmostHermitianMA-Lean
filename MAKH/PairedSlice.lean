module

public import MAKH.PairedDeficit

@[expose] public section

/-!
# Mixed horizontal and vertical variations

The parameter s here chooses the test direction H+sZ. The admissible
parameter interval for taking derivatives along it may shrink with s.
Only positivity of the second derivative is used for every real s.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h H Z : ℝ → V} {ρ B m p q r L : ℝ} {u w : V → ℝ}
  {U : V × V → ℝ} {ψ : ℝ → ℝ} {S : ℝ → V →L[ℝ] V}

/-- Matrix of the fiber Hessian of the endpoint value, at fixed base point. -/
def Represents (S : ℝ → V →L[ℝ] V) (U : V × V → ℝ) (h : ℝ → V) : Prop :=
  ∀ z ∈ segment, ∀ X Y : V, ⟪S z X,Y⟫ = fderiv ℝ (fderiv ℝ U) (0,h z) (0,X) (0,Y)

/-- The derivative in two independent directions, with the second vertical. -/
def mixedEndpoint (U : V × V → ℝ) (h : ℝ → V)
    (X : V) (H Z : ℝ → V) (z : ℝ) :=
  fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (0,Z z)

theorem endpoint_cont (hh : ContinuousOn h segment)
    (hc : ∀ z ∈ segment, ContDiffAt ℝ 2 U (0,h z))
    (X Y : V) (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment) :
    ContinuousOn (fun z => fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (Y,Z z)) segment := by
  let y := fun z => ((0:V),h z)
  have h₁ : ContinuousOn y segment := continuousOn_const.prodMk hh
  have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ U) ∘ y) segment := fun z hz =>
    (((show ContDiffAt ℝ 2 U (y z) from hc z hz).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
      (by simp)).continuousAt.comp_continuousWithinAt (h₁ z hz)
  exact (h₂.clm_apply (continuousOn_const.prodMk hH)).clm_apply (continuousOn_const.prodMk hZ)

theorem endpoint_shift (hh : ContinuousOn h segment)
    (hc : ∀ z ∈ segment, ContDiffAt ℝ 2 U (0,h z))
    (hS : Represents S U h) (X : V) (hH : ContinuousOn H segment)
    (hZ : ContinuousOn Z segment) (s : ℝ) :
    (∫ z, endpointB U h X (shift H Z s) z ∂intervalLaw) =
      (∫ z, endpointB U h X H z ∂intervalLaw) +
      2*s*(∫ z, mixedEndpoint U h X H Z z ∂intervalLaw) +
      s^2*(∫ z, ⟪S z (Z z),Z z⟫ ∂intervalLaw) := by
  have hi : Integrable (endpointB U h X H) intervalLaw :=
    law_int (endpoint_cont hh hc X X hH hH)
  have hj : Integrable (mixedEndpoint U h X H Z) intervalLaw :=
    law_int (endpoint_cont hh hc X 0 hH hZ)
  have hk : Integrable (endpointB U h 0 Z) intervalLaw :=
    law_int (endpoint_cont hh hc 0 0 hZ hZ)
  have he : (∫ z, ⟪S z (Z z),Z z⟫ ∂intervalLaw) =
      ∫ z, endpointB U h 0 Z z ∂intervalLaw :=
    integral_congr_ae (ae_segment.mono fun z hz => hS z hz _ _)
  have hm : Integrable (fun z => endpointB U h X H z + 2*s*mixedEndpoint U h X H Z z) intervalLaw :=
    hi.add (hj.const_mul _)
  rw [he, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi (hj.const_mul _),
    ← integral_add hm (hk.const_mul _)]
  refine integral_congr_ae (ae_segment.mono ?_)
  intro z hz
  have hs := (hc z hz).isSymmSndFDerivAt (by simp) (0,Z z) (X,H z)
  have hv : (X,shift H Z s z) = (X,H z) + s • ((0:V),Z z) := by simp [shift]
  unfold endpointB mixedEndpoint
  simp only [hv,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,hs]
  ring

variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem Data.endpoint (hd : Data m ρ B r p q L u w U ψ h) :
    ∀ z ∈ segment, ContDiffAt ℝ 2 U (0,h z) := by
  obtain ⟨hρ,_,hb,_,_,_,_,_,hU,_⟩ := hd
  exact fun z hz => hU _ (by simpa using hρ) _ ((hb z hz).trans_lt (half_lt_self hρ))

/-- Polarization identity on the actual horizontal/vertical plane. -/
theorem Q_shift (hd : Data m ρ B r p q L u w U ψ h)
    (hS : Represents S U h) (X : V) (hH : ContinuousOn H segment)
    (hZ : ContinuousOn Z segment) (s : ℝ) :
    Q B r p q L u w U h X (shift H Z s) =
      Q B r p q L u w U h X H +
      2*s*(L*r^2*mixedForm B r p q (fderiv ℝ w 0 X) h H Z -
        ∫ z, mixedEndpoint U h X H Z z ∂intervalLaw) +
      s^2*(L*r^2*(p*cost intervalLaw id B Z/r^2 + (q+p^2-2*p)*speed B r h Z ^ 2) -
        ∫ z, ⟪S z (Z z),Z z⟫ ∂intervalLaw) := by
  unfold Q
  rw [weight_shift hd.2.1 hH hZ,endpoint_shift hd.2.1 hd.endpoint hS X hH hZ]
  ring

omit [CompleteSpace V] in
theorem mean_shift (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment)
    (hHm : (∫ z, H z ∂intervalLaw) = 0) (hZm : (∫ z, Z z ∂intervalLaw) = 0)
    (s : ℝ) : (∫ z, shift H Z s z ∂intervalLaw) = 0 := by
  have hi : Integrable (fun z => s • Z z) intervalLaw := (law_int hZ).smul s
  unfold shift
  rw [integral_add (law_int hH) hi, integral_smul,hHm,hZm,smul_zero,add_zero]

end MAKH.Paired
