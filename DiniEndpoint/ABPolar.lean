module

public import MAKH.OrbitTransportSmooth
public import MAKH.IntrinsicLaplace
public import MAKH.OrbitTransportInverse
public import MAKH.PairedPolar

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB
open MAKH.Intrinsic
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2000000

theorem raw_chart {J : EndField E M} (hJ : IsComplexField J)
    (p : M) {y : M} (hy : y ∈ (extChartAt I₀ p).source)
    (X Y : TangentSpace I₀ y) :
    let τ := trivializationAt E (TangentSpace I₀) p
    let z := extChartAt I₀ p y
    (τ (⟨y,TwoPoint.raw J y X Y⟩ : TangentBundle I₀ M)).2 =
      Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
        (τ (⟨y,X⟩ : TangentBundle I₀ M)).2 (τ (⟨y,Y⟩ : TangentBundle I₀ M)).2 := by
  intro τ z
  have hz := (extChartAt I₀ p).map_source hy
  have ht : y ∈ τ.baseSet := by simpa [τ] using hy
  have hr (Z : TangentSpace I₀ y) : chartTangent p z (τ (⟨y,Z⟩ : TangentBundle I₀ M)).2 = Z := by
    have h := chart_recovers p hy Z
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht] at h
    exact h
  apply (chartTangent_invertible p hz).injective
  rw [hr]
  have h := driftMap_chart J hJ p z hz (τ (⟨y,X⟩ : TangentBundle I₀ M)).2
    (τ (⟨y,Y⟩ : TangentBundle I₀ M)).2
  dsimp only at h
  erw [hr X,hr Y] at h
  unfold TwoPoint.raw
  rw [← h,show (extChartAt I₀ p).symm z = y from (extChartAt I₀ p).left_inv hy]

variable {J : EndField E M} {x : M}

theorem raw_smooth (hJ : IsComplexField J) {X Y : (p : M) → TangentSpace I₀ p}
    (hX : ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle I₀ M)) x)
    (hY : ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle I₀ M)) x) :
    ContMDiffAt I₀ (I₀).tangent ∞
      (fun p => (⟨p,TwoPoint.raw J p (X p) (Y p)⟩ : TangentBundle I₀ M)) x := by
  have hr : range I₀ = univ := by simp [mfld_simps]
  rw [contMDiffAt_section_iff,contMDiffAt_iff_source,hr,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hX hY ⊢
  let a := extChartAt I₀ x
  have ho : IsOpen a.target := by simpa [a,mfld_simps] using (chartAt E x).open_target
  have hd := ho.contDiffOn_iff.mp (driftMap_smooth J hJ x) (mem_extChartAt_target x)
  apply ((hd.clm_apply hX).clm_apply hY).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x] with z hz
  have he := raw_chart hJ x (a.map_target hz) (X _) (Y _)
  dsimp only at he
  rw [a.right_inv hz] at he
  exact he

theorem polar_smooth (hJ : IsComplexField J) {X Y : (p : M) → TangentSpace I₀ p}
    (hX : ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle I₀ M)) x)
    (hY : ContMDiffAt I₀ (I₀).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle I₀ M)) x) :
    ContMDiffAt I₀ (I₀).tangent ∞
      (fun p => (⟨p,polarDrift J p (X p) (Y p)⟩ : TangentBundle I₀ M)) x := by
  have ha := ContMDiffAt.add_sectionAlong (b:=id)
    (s:=fun p => TwoPoint.raw J p (X p) (Y p))
    (t:=fun p => TwoPoint.raw J p (Y p) (X p))
    (raw_smooth hJ hX hY) (raw_smooth hJ hY hX)
  have hc : ContMDiffAt I₀ 𝓘(ℝ) ∞ (fun _ : M => (2:ℝ)⁻¹) x := contMDiffAt_const
  exact hc.smul_totalSpace ha

end MAKH.AB
