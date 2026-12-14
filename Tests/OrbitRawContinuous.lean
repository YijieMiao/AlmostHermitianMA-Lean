module

import MAKH

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
open MAKH MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2000000


example {J : EndField E M} (hJ : IsComplexField J)
    {s : Set ℝ} {y : ℝ → M} {X Y : ∀ z, TangentSpace I₀ (y z)}
    (hX : ContinuousOn (fun z => (⟨y z,X z⟩ : TangentBundle I₀ M)) s)
    (hY : ContinuousOn (fun z => (⟨y z,Y z⟩ : TangentBundle I₀ M)) s) :
    ContinuousOn (fun z => (⟨y z,TwoPoint.raw J (y z) (X z) (Y z)⟩ : TangentBundle I₀ M)) s :=
  raw_continuous hJ hX hY

example [CompactSpace M] [IsRiemannianManifold I₀ M]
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
        TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T z X)) (P z 1 (T z X)) :=
  raw_pullback_cont hJ hP hc hT X
