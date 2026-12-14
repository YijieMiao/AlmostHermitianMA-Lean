module

public import MAKH.CTWPathNormalize
public import MAKH.CTWSolveResidual
public import MAKH.CTWSolveOpen

@[expose] public section

/-!
# A strict Fréchet derivative for the relative log volume

In a real Banach algebra of functions one can take a logarithm near
the identity by inverting the exponential. For a bounded mixed wedge
product this gives a strict Fréchet derivative of the log volume.
-/

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.Abp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {M : Type*} [TopologicalSpace M]

/-- Construct a local logarithm of a Banach-algebra-valued volume. The
derivative at the identity is the derivative of the original volume. -/
theorem local_log_volume (ev : Y →L[ℝ] C(M,ℝ))
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    {V : X → Y} {L : X →L[ℝ] Y} (hV : HasStrictFDerivAt V L 0) (h0 : V 0 = 1) :
    ∃ A : X → Y, A 0 = 0 ∧ HasStrictFDerivAt A L 0 ∧
      ∀ᶠ z in 𝓝 (0:X), ∀ p, ev (V z) p = Real.exp (ev (A z) p) := by
  let +nondep : NormedAlgebra ℚ Y := NormedAlgebra.restrictScalars ℚ ℝ Y
  let I := ContinuousLinearEquiv.refl ℝ Y
  have h : HasStrictFDerivAt NormedSpace.exp (I : Y →L[ℝ] Y) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Y)
  let B := h.localInverse _ I _
  have h₀ : V 0 = NormedSpace.exp (0:Y) := by rw [h0,NormedSpace.exp_zero]
  have hB : HasStrictFDerivAt B (I.symm : Y →L[ℝ] Y) (V 0) := by
    rw [h₀]
    exact h.to_localInverse
  refine ⟨B ∘ V,?_,hB.comp 0 hV,?_⟩
  · rw [Function.comp_apply,h₀]
    exact h.localInverse_apply_image
  · have ht : Tendsto V (𝓝 0) (𝓝 (NormedSpace.exp (0:Y))) := h₀ ▸ hV.continuousAt.tendsto
    filter_upwards [ht.eventually h.eventually_right_inverse] with z hz
    intro p
    let f : Y →+* ℝ := {
      toFun := fun a ↦ ev a p
      map_zero' := by simp
      map_one' := he p
      map_add' := fun a b ↦ by simp
      map_mul' := fun a b ↦ hmul a b p }
    have hf : Continuous f := ((ContinuousMap.evalCLM ℝ p).comp ev).continuous
    change f (V z) = Real.exp (f (B (V z)))
    rw [Real.exp_eq_exp_ℝ,← NormedSpace.map_exp f hf]
    exact congrArg f hz.symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

/-- A bounded multilinear realization of the mixed volumes. Only the
diagonal value is prescribed, so the choice of polarization is free. -/
def MixedVolume (n : ℕ) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y) : Prop :=
  ∃ W : (ℝ × X) [×n]→L[ℝ] Y, ∀ z : X, ∀ p,
    realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
    ev (W (fun _ ↦ (1,z))) p • realWedge (atCenter ωg p) (center_skew hw p) ^ n

/-- The nonlinear normalized residual and its canonical derivative are
constructed from mixed products, without an assumption of differentiability. -/
theorem residual_of_mixed (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hW : MixedVolume n hw ev ι) (m : X →L[ℝ] ℝ) :
    ∃ (A : X → Y) (L : X →L[ℝ] Y), A 0 = 0 ∧
      HasStrictFDerivAt A (L - m.smulRight 1) 0 ∧
      (∀ z, Canonical n hw (ev (ι z)) (ev (L z))) ∧
      ∀ᶠ z in 𝓝 (0:X), ∀ p,
        realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
          (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
        Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  obtain ⟨W,hW⟩ := hW
  let V := fun z : X ↦ W (fun _ ↦ (1,z))
  have hV : ContDiff ℝ 1 V := W.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_const.prodMk contDiff_id)
  have h0 : V 0 = 1 := by
    apply hev
    ext p
    rw [he]
    have hn := realWedge_power_ne_zero hd _ (frame_square hJ p (mem_extChartAt_target p))
      (atCenter ωg p) (center_skew hw p) (center_type hw p) (center_positive hw p)
    apply smul_left_injective ℝ hn
    simp only [one_smul]
    have hx : (ev (ι 0) : M → ℝ) = 0 := by simp
    simpa only [hx,zero_potentialForm,V] using (hW 0 p).symm
  obtain ⟨B,hB,hL,hvol⟩ := local_log_volume ev he hmul
    (hV.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero) h0
  let A := B - ⇑(m.smulRight (1:Y))
  let L := fderiv ℝ V 0
  have hdA : HasStrictFDerivAt A (L - m.smulRight 1) 0 :=
    hL.sub (m.smulRight (1:Y)).hasStrictFDerivAt
  have hA : ∀ᶠ z in 𝓝 (0:X), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
    filter_upwards [hvol] with z hz
    intro p
    have hr : ev (A z) p + m z = ev (B z) p := by
      change ev (B z - m z • (1:Y)) p + m z = _
      rw [map_sub,map_smul]
      change ev (B z) p - m z * ev 1 p + m z = _
      rw [he,mul_one,sub_add_cancel]
    rw [hr,← hz p]
    exact hW z p
  exact ⟨A,L,by simp [A,hB],hdA,canonical_of_residual hw ev ι L m 1 he hdA hA,hA⟩

end MAKH.CTW
