module
public import MAKH.AccelExp
public import MAKH.AccelMove
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

def Radial {x : M} (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)) : Prop :=
  (∀ Z, P 0 Z = Z) ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z,
    ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞
      (fun s ↦ TotalSpace.mk' E (maximalGeodesic I₀ M x X s) (P s Z)) t ∧
    alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X) (fun s ↦ P s Z) t = 0

theorem radial_exists [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
    {x : M} (X : TangentSpace I₀ x) :
    ∃ P, Radial X P := by
  obtain ⟨r,hr,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), t • X ∈ ball 0 r :=
    (continuousAt_id.smul continuousAt_const).eventually (isOpen_ball.mem_nhds
      (by simpa using hr : (0:ℝ) • X ∈ ball 0 r))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hi : -(δ/2) < (0:ℝ) := by linarith
  have hj : (0:ℝ) < δ/2 := by linarith
  have hb : ∀ t ∈ Icc (-(δ/2)) (δ/2), t • X ∈ ball 0 r := by
    intro t ht
    apply hs
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I₀ x)
  unfold Radial
  rw [show maximalGeodesic I₀ M x X = (fun t : ℝ => riemannianExp I₀ M x (t • X))
    from (funext (riemannianExp_smul x X)).symm]
  refine ⟨(hn x).radialParallelLinearMap b X (hi.trans hj).le hb,
    (hn x).radialParallelLinearMap_apply_zero b X (hi.trans hj).le hb,?_⟩
  filter_upwards [Icc_mem_nhds hi hj] with t ht
  intro Z
  refine ⟨(hn x).contMDiffAt_radialParallelLinearMap_apply b X (hi.trans hj).le hb Z (hb t ht),?_⟩
  simp only [IsNormalDomain.radialParallelLinearMap_apply]
  exact (hn x).alongCurve_radialParallel_eq_zero b X (hi.trans hj).le hb Z ht




theorem radial_coords {x : M} {X : TangentSpace I₀ x}
  {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (p : M) (hx : x ∈ (extChartAt I₀ p).source)
    (hp : Radial (x:=x) X P) (Z : TangentSpace I₀ x) :
    let γ := maximalGeodesic I₀ M x X
    let c := extChartAt I₀ p ∘ γ
    let v := sectionCoord ℝ (F:=E) (V:=TangentSpace I₀) γ (fun s => P s Z) p
    v 0 = (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x Z ∧
      ContDiffAt ℝ ∞ v 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt v (-coeff E p (c s) (v s) (deriv c s)) s := by
  intro γ c v
  have h0 : γ 0 ∈ (extChartAt I₀ p).source := by simpa [γ,maximalGeodesic_zero] using hx
  have hγ := geodesic_smooth X
  refine ⟨?_,?_,?_⟩
  · have ht {y : M} (B : TangentSpace I₀ y) (hy : y=x) (hb : B=Z) :
        (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ y B =
          (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x Z := by
      subst y;rw [hb]
    unfold v
    rw [sectionCoord_apply]
    exact ht _ (maximalGeodesic_zero _ _) (hp.1 Z)
  · have hb : γ 0 ∈ (trivializationAt E (TangentSpace I₀) p).baseSet := by simpa using h0
    exact (contMDiffWithinAt_univ.mp ((contMDiffWithinAt_sectionCoord_iff (V:=TangentSpace I₀) γ (fun s => P s Z)
      (hγ.contMDiffWithinAt (s:=univ)) hb).mpr
        (hp.2.self_of_nhds Z).1.contMDiffWithinAt)).contDiffAt
  · filter_upwards [hp.2,hγ.continuousAt.eventually
      ((isOpen_extChartAt_source (I:=I₀) p).mem_nhds h0),
      isOpen_geodesicInterval.mem_nhds (show (0:ℝ) ∈ geodesicInterval I₀ M x X
        from zero_mem_geodesicInterval)] with s hs ht hu
    have h : coeff E p (c s) = localConnection E p (γ s) := by
      unfold coeff c;rw [Function.comp_apply,Function.comp_apply,(extChartAt I₀ p).left_inv ht]
    rw [h]
    exact parallel_coord_deriv p ht
      (((isGeodesicCurveOnFrom_maximalGeodesic x X).isGeodesicCurveOn.contMDiffAt_infty
        (isOpen_geodesicInterval.mem_nhds hu)).mdifferentiableAt (by simp))
      _ ((hs Z).1.mdifferentiableAt (by simp)) (hs Z).2

end MAKH.Accel
