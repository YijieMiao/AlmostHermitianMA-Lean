module
public import DiniEndpoint.ABLLLog
public import DiniEndpoint.ABDetPhase
public import DiniEndpoint.ABGaugeCover
public import MAKH.MaxBaseDriftNorm

/-! Uniform geometric constants for the differential inequality. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x


structure GeoBounds (n : ℕ) (hw : IsPositiveForm J ωg) (R C B : ℝ) : Prop where
  raw_nonneg : 0 ≤ R
  raw : ∀ (x : M) (X Y : TangentSpace I₀ x), ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖
  large : 3+2*R ≤ C
  cone : 1 ≤ C
  bone : 1 ≤ B
  high : DiagonalGauge.highConstant n C ≤ B
  speed : DiagonalGauge.speedConstant C ≤ B
  energy : 1000*(1+C) ≤ B
  curvature : GeoPath.CurvatureBound I₀ M C
  slope : CurvatureSlope I₀ M C
  gauge : ∀ u F : M → ℝ, Auxiliary.LogVolume n hw u F → ∀ x,
    ∃ Q : DiagonalGauge n J ωg u F x, Q.controls C

theorem uniform_geo [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ R C B, GeoBounds n hw R C B := by
  obtain ⟨R,hR,hr⟩ := GeoPath.uniform_raw J hJ
  obtain ⟨c,hc,hq⟩ := uniform_gauge hd hJ hw
  obtain ⟨k,_,hk⟩ := GeoPath.curvature_bound (I:=I₀) (M:=M)
  obtain ⟨s,_,hs⟩ := curvature_slope (E:=E) (M:=M)
  let C := max (3+2*R) (max (gaugeConstant n c) (max k s))
  have h₁ : 3+2*R ≤ C := le_max_left _ _
  have h₂ : gaugeConstant n c ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : max k s ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  let B := max (1000*(1+C)) (max (DiagonalGauge.highConstant n C) (DiagonalGauge.speedConstant C))
  have h₄ : 1000*(1+C) ≤ B := le_max_left _ _
  refine ⟨R,C,B,hR,hr,h₁,by linarith,by linarith,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),h₄,?_,hs.mono ((le_max_right _ _).trans h₃),?_⟩
  · intro y X Y Z
    have he := (le_max_left k s).trans h₃
    exact (hk y X Y Z).trans (by gcongr)
  · intro v G hv y
    obtain ⟨Q,hQ⟩ := hq v G hv y
    exact ⟨Q,Q.controls_of_bound hd hJ hw hg (zero_le_one.trans hc) hQ h₂⟩

end MAKH.AB
