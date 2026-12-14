module

public import MAKH.TwoPointBall
public import MAKH.GeoPathCompat
public import MAKH.GeoPathHolder

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.AH MAKH.Intrinsic MAKH.Riemannian
open Manifold

variable {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

local notation "MetricField" => ContMDiffRiemannianMetric I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)

omit [FiniteDimensional ℝ E] in
theorem center_bilinear (hm : ∀ p (X Y : TangentSpace I₀ p), χ p X (J p Y) = ⟪X,Y⟫)
    (x : M) (X Y : TangentSpace I₀ x) :
    atCenter χ x X (inFrame J x (chartAt E x x) Y) = ⟪X,Y⟫ := by
  let p := extChartAt I₀ x x
  let z := (extChartAt I₀ x).symm p
  change χ z (chartTangent x p X) (chartTangent x p (inFrame J x p Y)) = _
  erw [frame_intertwines J x (mem_extChartAt_target x),hm]
  have he := GeoPath.chart_recovers x (mem_extChartAt_source (I:=I₀) x) X
  have hf := GeoPath.chart_recovers x (mem_extChartAt_source (I:=I₀) x) Y
  rw [continuousLinearMapAt_trivializationAt_self] at he hf
  have aux (q : M) (v w : TangentSpace I₀ q) (hq : q = x) (hv : v = X) (hw : w = Y) :
      inner ℝ v w = inner ℝ X Y := by
    subst q
    subst v
    subst w
    rfl
  exact aux _ _ _ (extChartAt_to_inv x) he hf

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Riemannian volume with a prescribed metric on the tangent bundle. In
particular the metric may differ from the one defining the distance. -/
def metricVolume (g : MetricField) : Measure M :=
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  riemannianVolume I₀ M

variable [ConnectedSpace M]

set_option maxHeartbeats 1400000 in
theorem metric_integral_of_lipschitz (hchart : Mollify.ChartDistance E M)
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (g : MetricField) (hg : ∀ p X Y, χ p X (J p Y) = g.inner p X Y)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x y, |φ x - φ y| ≤ L*dist x y) →
      ∃ τ : M → ℝ, TraceDensity n hw hχ φ τ ∧ Integrable τ (metricVolume g) ∧
        ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ R →
          (∫ y in ball x r, τ y ∂metricVolume g) ≤ C*r^(2*n-1) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  have hm : ∀ p (X Y : TangentSpace I₀ p), χ p X (J p Y) = ⟪X,Y⟫ := hg
  have hw' : IsPositiveForm J ωg := hw
  have hχ' : IsPositiveForm J χ := hχ
  exact integral_of_lipschitz hchart hd hn hj hw' hχ' (center_bilinear hm) hL

end MAKH.TwoPoint


