module
public import MAKH.BTIntegral
public import MAKH.BTDifferential

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {z : E} {R : ℝ} {n : ℕ}

/-- Sum complex directional fluxes on the ball before taking the real part. -/
theorem zero_div (J : E →L[ℝ] E) (v : Fin n → E) (F : Fin n → E → ℂ)
    (hc : ∀ i, ∀ x ∈ closedBall z R, ContDiffAt ℝ 1 (F i) x)
    (hz : ∀ i, ∀ᶠ x in 𝓝ˢ (sphere z R), F i x = 0) :
    let g := fun x => (∑ i, dir J (v i) (F i) x).re
    IntegrableOn g (closedBall z R) ∧ (∫ x in closedBall z R, g x) = 0 := by
  let K := closedBall z R
  have h (i : Fin n) (X : E) : IntegrableOn (fun x => fderiv ℝ (F i) x X) K :=
    (show ContinuousOn _ K from fun x hx =>
      (((hc i x hx).continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y:=X))).continuousWithinAt).integrableOn_compact
        (isCompact_closedBall _ _)
  have hi (i) : IntegrableOn (dir J (v i) (F i)) K :=
    (h i _).add ((h i _).const_mul _)
  have hu : IntegrableOn (fun x => ∑ i, dir J (v i) (F i) x) K :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine ⟨hu.re,?_⟩
  have he : (∫ x in K, ∑ i, dir J (v i) (F i) x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold dir
    rw [integral_add (h i _) ((h i _).const_mul _), integral_const_mul,
      integral_deriv_zero (hc i) (hz i),integral_deriv_zero (hc i) (hz i),mul_zero,zero_add]
  exact (integral_re hu).trans (by rw [he]; rfl)

end MAKH.BT
