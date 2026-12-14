module

public import MAKH.BTApproxTilt
public import MAKH.BTIndependent


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory MAKH.Strong
attribute [local instance] jetNorm jetSpace

variable {n : ℕ} {J : E →L[ℝ] E} {z : E} {R : ℝ} {u : E → ℝ}

/-- In constant complex coordinates the density is a continuous function
of the ordinary Hessian alone. -/
theorem density_of_hessian (J : E →L[ℝ] E) (v : Fin n → E) :
    ∃ D : Tensor E → ℝ, Continuous D ∧
      ∀ (f : E → ℝ) (y : E), ContDiffAt ℝ 2 f y → density J v f y = D (Jet.d2 f y) := by
  let a := fun V W : E => fun H : Tensor E => -H V (J W) - -H W (J V)
  let b := fun V W : E => fun H => (a V W H + a (J V) (J W) H) / 2 / 2
  let m := fun H => Matrix.of fun i k =>
    (⟨b (v i) (J (v k)) H,b (v i) (v k) H⟩ : ℂ)
  refine ⟨fun H => (m H).det.re,?_,?_⟩
  · have ha (V W : E) : Continuous (a V W) := by unfold a; fun_prop
    have hb (V W : E) : Continuous (b V W) :=
      (((ha V W).add (ha (J V) (J W))).div_const _).div_const _
    have hm : Continuous m := by
      apply continuous_matrix
      intro i k
      convert (Complex.continuous_ofReal.comp (hb (v i) (J (v k)))).add
        ((Complex.continuous_ofReal.comp (hb (v i) (v k))).mul
          (continuous_const (y:=Complex.I))) using 1
      funext H
      exact (Complex.re_add_im (m H i k)).symm
    exact Complex.continuous_re.comp hm.matrix_det
  · intro f y hy
    have he (V W : E) : fderiv ℝ (Chart.dc (fun _ => J) f) y V W =
        -Jet.d2 f y V (J W) := by
      simpa [Chart.realHessian,Chart.covJ,Jet.d2] using
        Chart.covariant_dc 0 hy (differentiableAt_const J) V W
    simp only [density,matrix,Chart.complexHessian,Chart.type11,Chart.ddc,he,m,b,a]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Classical C² potentials in the closed cone have an approximation
with convergence of all continuous test integrals, including boundary
tests. -/
theorem approx_c2 (v : Fin n → E) (hR : 0 < R)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 u y X X + Jet.d2 u y (J X) (J X)) :
    Approx J v z R u (density J v u) := by
  obtain ⟨w,hw,ht,B,hB⟩ := c2_sequence hR hu hp
  have hs := isCompact_closedBall z R
  have hc : ContinuousOn u (closedBall z R) :=
    fun y hy => (hu y hy).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hw.uniform_bound (by
    simpa only [Real.norm_eq_abs] using hs.exists_bound_of_continuousOn hc)
  obtain ⟨D,hD,he⟩ := density_of_hessian J v
  have hd (k) (y) (hy : y ∈ closedBall z R) :
      density J v (w k) y = D (Jet.d2 (w k) y) :=
    he _ _ ((hw.1 k y hy).1.of_le (by simp))
  have hbd := isCompact_closedBall (0 : Tensor E) B
  obtain ⟨L,hL⟩ := hbd.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨w,C,hw.1,hw.2.1,hC,hw.2.2,fun g hg _ => ?_⟩
  obtain ⟨G,hG⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun k y => g y * density J v (w k) y)
    (f:=fun y => g y * density J v u y) (fun _ => G*L)
    ?_ ?_ (integrableOn_const hs.measure_lt_top.ne) ?_
  · exact Eventually.of_forall fun k =>
      (hg.continuousOn.mul ((hw.1 k).continuousOn v)).aestronglyMeasurable measurableSet_closedBall
  · apply Eventually.of_forall
    intro k
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have hm : Jet.d2 (w k) y ∈ closedBall (0 : Tensor E) B := by
      simpa using hB k y hy
    rw [norm_mul,hd k y hy]
    exact mul_le_mul (hG y hy) (hL _ hm) (norm_nonneg _) ((norm_nonneg _).trans (hG y hy))
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    simp_rw [fun k => hd k y hy,he u y (hu y hy)]
    exact ((hD.tendsto _).comp (ht y hy)).const_mul _

/-- Consequently the product for *any* decreasing regularization of
a C² plurisubharmonic potential agrees with its classical determinant. -/
theorem weakEquation_c2 (hJ : ∀ X, J (J X) = -X) (v : Fin n → E) (hR : 0 < R)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 u y X X + Jet.d2 u y (J X) (J X)) :
    WeakEquation J v z R u (density J v u) :=
  (approx_c2 v hR hu hp).weakEquation hJ hR

end MAKH.BT
