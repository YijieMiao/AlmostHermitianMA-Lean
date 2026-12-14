module

public import MAKH.OrbitTransportSlope

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}


omit [CompactSpace M] [IsRiemannianManifold I₀ M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
    [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem read_chart_tangent (p : M) {z : E} (hz : z ∈ (extChartAt I₀ p).target)
    (V : E) :
    (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ ((extChartAt I₀ p).symm z)
      (chartTangent p z V) = V := by
  apply (chartTangent_invertible p hz).injective
  have h := chart_recovers p ((extChartAt I₀ p).map_target hz) (chartTangent p z V)
  erw [(extChartAt I₀ p).right_inv hz] at h
  exact h

theorem pairSlope_smooth
    (hf : ∀ p : M, ∀ v : E × E × E, v.1 ∈ (extChartAt I₀ p).target →
      ContDiffAt ℝ ∞ (inPairChart E f p) v) :
    SmoothTriple E (fun x V X Y => pairSlope f x x X Y V) := by
  intro p w hw
  have h1 : SmoothPair E f := fun p v hv => (hf p v hv).of_le (by simp)
  let D := fderiv ℝ (inPairChart E f p)
  let Γ := Accel.coeff E p
  let H := fun t : E × E × E × E => D (t.1,t.2.2.1,t.2.2.2)
    (t.2.1,-Γ t.1 t.2.2.1 t.2.1,-Γ t.1 t.2.2.2 t.2.1)
  have hd : ContDiffAt ℝ ∞ D (w.1,w.2.2.1,w.2.2.2) :=
    (hf p _ hw).fderiv_right (by simp)
  have hΓ : ContDiffAt ℝ ∞ Γ w.1 := Accel.coeff_smooth p hw
  have hΓ' : ContDiffAt ℝ ∞ (fun t : E × E × E × E => Γ t.1) w :=
    hΓ.comp w contDiffAt_fst
  have hD : ContDiffAt ℝ ∞ (fun t : E × E × E × E => D (t.1,t.2.2.1,t.2.2.2)) w :=
    hd.comp w (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have hh : ContDiffAt ℝ ∞ H w :=
    hD.clm_apply (contDiffAt_snd.fst.prodMk
      ((((hΓ'.clm_apply contDiffAt_snd.snd.fst).clm_apply contDiffAt_snd.fst).neg).prodMk
        (((hΓ'.clm_apply contDiffAt_snd.snd.snd).clm_apply contDiffAt_snd.fst).neg)))
  refine (hh.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (extChartAt_target_mem_nhds' hw)] with t ht
  have hz : t.1 ∈ (extChartAt I₀ p).target := ht
  dsimp only [inTripleChart]
  rw [pairSlope_eq h1 p _ ((extChartAt I₀ p).map_target hz)]
  simp only [pairSlope,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    _root_.neg_apply,(extChartAt I₀ p).right_inv hz,read_chart_tangent p hz]
  rfl

omit [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem raw_pair_smooth (J : EndField E M) (hJ : IsComplexField J) :
    ∀ p : M, ∀ v : E × E × E, v.1 ∈ (extChartAt I₀ p).target →
      ContDiffAt ℝ ∞ (inPairChart E (fun x X Y => inner ℝ (TwoPoint.raw J x X X) Y) p) v := by
  intro p v hv
  have hg := chartMetric_isChartMetric (E:=E) p
  let D (z : E) := Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  have hd : ContDiffAt ℝ ∞ D v.1 := hg.1.contDiffOn_iff.mp (driftMap_smooth J hJ p) hv
  have hc : ContDiffAt ℝ ∞ (fun t : E × E × E =>
      chartMetric p t.1 (D t.1 t.2.1 t.2.1) t.2.2) v :=
    ((((hg.smoothAt hv).comp v contDiffAt_fst).clm_apply
      (((hd.comp v contDiffAt_fst).clm_apply contDiffAt_snd.fst).clm_apply
        contDiffAt_snd.fst)).clm_apply contDiffAt_snd.snd)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hg.1.mem_nhds hv)] with t ht
  change inner ℝ (TwoPoint.raw J ((extChartAt I₀ p).symm t.1)
    (chartTangent p t.1 t.2.1) (chartTangent p t.1 t.2.1)) (chartTangent p t.1 t.2.2) = _
  have he := driftMap_chart J hJ p t.1 ht t.2.1 t.2.1
  dsimp only at he
  unfold TwoPoint.raw
  rw [he,chartMetric_apply]



end MAKH.Orbit


