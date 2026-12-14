module

public import MAKH.BTMeasureOverlap
public import MAKH.BTFrameVolume
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}
variable {I : E →L[ℝ] E} {T : OpenPartialHomeomorph E E} {p : E} {ψ P a : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Reference volumes can be chosen whenever the real dimension is 2n. -/
theorem reference_exists (hd : Module.finrank ℝ E = 2*n) :
    Nonempty (E ≃ₗ[ℝ] (Fin n → ℂ)) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  simp [Module.finrank_pi_fintype,hd,mul_comm]

/-- After division by the constant frame volumes the two local measures
agree on overlaps. This works for singular measures as well as for
continuous densities. The reference isomorphism is arbitrary. -/
theorem Represents.invariant {μ : Measure (ball z R)} {ν : Measure (ball p r)}
    (h : Represents J v z R (u+ψ) μ) {b : Fin n → E}
    (h' : Represents I b p r (u ∘ T + P) ν)
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hb : SpansComplex I b) (B : E ≃ₗ[ℝ] (Fin n → ℂ))
    (hp : DecreasingPSH J z R (u+ψ))
    (hu : ∃ C : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ C)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball p r) :
    ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
      (∀ x ∈ closedBall p r, G (T x) = g x) ∧
      (∫ x : ball p r, g x ∂ν) / frameVolume B I b =
        (∫ y : ball z R, G y ∂μ) / frameVolume B J v := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨l,hl,_,hL⟩ := transport_decreases (n := n) hJ hI hM hT hC hψ hP he hw hu
  let D (x : E) := |(fderiv ℝ T x).det|
  have hDc : ContinuousOn D (closedBall p r) := fun x hx =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hT x hx).continuousAt_fderiv (by simp))).abs.continuousWithinAt
  obtain ⟨G,hG,hS,hgi,hg',hchange⟩ := push_test T hK hM hT hi hDc hg hs
  refine ⟨G,hG,hS,hgi,?_,?_⟩
  · intro x hx
    have hD : D x ≠ 0 := abs_ne_zero.mpr (LinearMap.isUnit_det (fderiv ℝ T x).toLinearMap
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr (hi x hx)))).ne_zero
    exact (hg' x hx).trans (mul_div_cancel_right₀ _ hD)
  let c := frameVolume B I b / frameVolume B J v
  have hi' (j : ℕ) :
      c * (∫ y in closedBall z R, G y * density J v (w j) y) =
        ∫ x in closedBall p r, g x * density I b (l j) x := by
    rw [hchange,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    dsimp only
    rw [hL j x hx,hv.density_jacobian B hJ _ (hC x hx).self_of_nhds b]
    unfold D c
    ring
  have heq : (∫ x : ball p r, g x ∂ν) = c * (∫ y : ball z R, G y ∂μ) :=
    tendsto_nhds_unique (h'.2 l hl g hg hs)
      (((h.2 w hw G hG hS).const_mul c).congr' (Eventually.of_forall hi'))
  rw [heq]
  unfold c
  field_simp [(hb.volume_pos B).ne',(hv.volume_pos B).ne']

end MAKH.BT
