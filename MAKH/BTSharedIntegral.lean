module

public import MAKH.BTSmoothMax
public import MAKH.BTWeak


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
variable {n : ℕ}

omit [InnerProductSpace ℝ E] in
/-- Smooth dependence of the fibre derivative on a parameter and base
point, applied twice below. -/
theorem partial_deriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℝ E] {F : ℝ → E → A} {p : ℝ × E} {m : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (m+1) (Function.uncurry F) p) :
    ContDiffAt ℝ m (fun q : ℝ × E => fderiv ℝ (F q.1) q.2) p := by
  have hc : ContDiffAt ℝ (m+1) (Function.uncurry (fun q : ℝ × E => F q.1)) (p,p.2) :=
    hf.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hc.fderiv contDiffAt_snd le_rfl

/-- Continuity of the parameter-dependent Monge–Ampère density. -/
theorem density_parametric (J : E →L[ℝ] E) (v : Fin n → E)
    {F : ℝ → E → ℝ} {p : ℝ × E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) p) :
    ContinuousAt (fun q : ℝ × E => density J v (F q.1) q.2) p := by
  have hD : ContDiffAt ℝ 1 (Function.uncurry
      (fun t => Chart.dc (fun _ => J) (F t))) p :=
    ((partial_deriv (m:=1) hf).clm_comp contDiffAt_const).neg
  have hD' := (partial_deriv (m:=0) hD).continuousAt
  have hs (V W : E) : ContinuousAt
      (fun q : ℝ × E => Chart.ddc (fun _ => J) (F q.1) q.2 V W) p :=
    ((hD'.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((hD'.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hh (V W : E) : ContinuousAt
      (fun q : ℝ × E => Chart.complexHessian (fun _ => J) (F q.1) q.2 V W) p :=
    (((hs V W).add (hs (J V) (J W))).div_const _).div_const _
  have he : ContinuousAt (fun q : ℝ × E => matrix J v (F q.1) q.2) p := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => ?_
    convert (Complex.continuous_ofReal.continuousAt.comp (hh (v i) (J (v k)))).add
      ((Complex.continuous_ofReal.continuousAt.comp (hh (v i) (v k))).mul
        (continuousAt_const (y:=Complex.I))) using 1
    funext q
    exact (Complex.re_add_im (matrix J v (F q.1) q.2 i k)).symm
  exact (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt.comp he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth parameter shifts converge in weighted mass on a compact ball.
The test need not be supported away from the boundary. -/
theorem integral_density_parametric (J : E →L[ℝ] E) (v : Fin n → E)
    {z : E} {R : ℝ} {F : ℝ → E → ℝ}
    (hf : ∀ p : ℝ × E, p.2 ∈ closedBall z R → ContDiffAt ℝ 2 (Function.uncurry F) p)
    {φ : E → ℝ} (hφ : ContinuousOn φ (closedBall z R)) :
    Tendsto (fun t => ∫ x in closedBall z R, φ x * density J v (F t) x) (𝓝 0)
      (𝓝 (∫ x in closedBall z R, φ x * density J v (F 0) x)) := by
  let g := fun q : ℝ × E => density J v (F q.1) q.2
  have hc (q : ℝ × E) (hq : q.2 ∈ closedBall z R) : ContinuousAt g q :=
    density_parametric J v (hf q hq)
  have hs := isCompact_closedBall z R
  have hb : ContinuousOn (fun p : ℝ × E => φ p.2 * g p)
      (Icc (-1:ℝ) 1 ×ˢ closedBall z R) :=
    (hφ.comp continuous_snd.continuousOn (show MapsTo Prod.snd (Icc (-1:ℝ) 1 ×ˢ closedBall z R) (closedBall z R) from fun _ h => h.2)).mul
      (fun q hq => (hc q hq.2).continuousWithinAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hb
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun t x => φ x * g (t,x)) (f:=fun x => φ x * g (0,x)) (fun _ => B)
    ?_ ?_ (integrableOn_const hs.measure_lt_top.ne) ?_
  · apply Eventually.of_forall
    intro t
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_closedBall
    exact hφ.mul fun x hx =>
      ((hc (t,x) hx).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  · filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)]
      with t ht
    exact (ae_restrict_mem measurableSet_closedBall).mono fun x hx => hB (t,x) ⟨ht,hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (continuousAt_const.mul
      ((hc (0,x) hx).comp (f:=fun t : ℝ => (t,x)) (by fun_prop))).tendsto

end MAKH.BT
