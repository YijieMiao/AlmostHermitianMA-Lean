module

public import MAKH.OrbitTransportSmooth
public import MAKH.OrbitTransportInverse
public import MAKH.PairedPolar

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2000000

private theorem raw_in_frame {J : EndField E M} (hJ : IsComplexField J)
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

/-- The true first-order correction is continuous along any two
continuous sections, including when their common endpoint varies. -/
theorem raw_continuous {J : EndField E M} (hJ : IsComplexField J)
    {s : Set ℝ} {y : ℝ → M} {X Y : ∀ z, TangentSpace I₀ (y z)}
    (hX : ContinuousOn (fun z => (⟨y z,X z⟩ : TangentBundle I₀ M)) s)
    (hY : ContinuousOn (fun z => (⟨y z,Y z⟩ : TangentBundle I₀ M)) s) :
    ContinuousOn (fun z => (⟨y z,TwoPoint.raw J (y z) (X z) (Y z)⟩ : TangentBundle I₀ M)) s := by
  intro a ha
  let p := y a
  let τ := trivializationAt E (TangentSpace I₀) p
  have hx := hX a ha
  have hy := hY a ha
  rw [FiberBundle.continuousWithinAt_totalSpace] at hx hy ⊢
  have hc : ContinuousWithinAt y s a := hx.1
  refine ⟨hc,?_⟩
  let D (z : E) := Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  have hd : ContinuousAt D (extChartAt I₀ p p) :=
    (driftMap_smooth J hJ p).continuousOn.continuousAt (extChartAt_target_mem_nhds p)
  have hz' : ContinuousWithinAt (fun z ↦ extChartAt I₀ p (y z)) s a :=
    (continuousAt_extChartAt (I:=I₀) p).comp_continuousWithinAt hc
  have hc' : ContinuousWithinAt (fun z ↦ D (extChartAt I₀ p (y z))) s a :=
    hd.comp_continuousWithinAt (f:=fun z ↦ extChartAt I₀ p (y z)) hz'
  refine ((hc'.clm_apply hx.2).clm_apply hy.2).congr_of_eventuallyEq_of_mem ?_ ha
  filter_upwards [hc (extChartAt_source_mem_nhds (I:=I₀) p)] with z hz
  exact raw_in_frame hJ p hz (X z) (Y z)

/-- Pull the drift back through the same parallel isometries that carry
the comparison fields. The pullback is continuous on the closed segment. -/
theorem raw_pullback_cont [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} (hJ : IsComplexField J)
    {x : M} {h : ℝ → TangentSpace I₀ x}
    {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)}
    {T : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x}
    (hP : ∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z))
    (hc : ∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X Paired.segment →
      ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
        TangentBundle I₀ M)) Paired.segment)
    (hT : ContinuousOn T Paired.segment) (X : TangentSpace I₀ x) :
    ∃ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment ∧
      ∀ z ∈ Paired.segment, P z 1 (W z) =
        TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T z X)) (P z 1 (T z X)) := by
  let y := fun z ↦ riemannianExp I₀ M x (h z)
  let Z : ∀ z, TangentSpace I₀ (y z) := fun z ↦ P z 1 (T z X)
  have hz : ContinuousOn (fun z ↦ (⟨y z,Z z⟩ : TangentBundle I₀ M)) Paired.segment :=
    hc _ (hT.clm_apply continuousOn_const)
  have hw := raw_continuous hJ (y:=y) (X:=Z) (Y:=Z) hz hz
  obtain ⟨W,hW,he⟩ := continuous_inverse (x:=x) (y:=y) (P:=fun z ↦ P z 1)
    (W:=fun z ↦ TwoPoint.raw J (y z) (Z z) (Z z))
    (fun z hz' ↦ by
      rw [show y z = maximalGeodesic I₀ M x (h z) 1 from riemannianExp_def _ _]
      exact (hP z hz' 1 (right_mem_Icc.mpr zero_le_one)).1)
    (fun v ↦ hc (fun _ ↦ v) continuousOn_const) hw
  exact ⟨W,hW,fun z hz' ↦ (he z hz').1⟩

end MAKH.Orbit
