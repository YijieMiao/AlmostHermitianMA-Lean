module

public import MAKH.OrbitTransportParallel
public import MAKH.OrbitTransportOperator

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
set_option maxHeartbeats 1600000

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {s : Set ℝ} {x : M} {h : ℝ → TangentSpace 𝓘(ℝ,E) x}
local notation "γ" => maximalGeodesic 𝓘(ℝ,E) M x

/-- In a single chart, the parallel pullbacks of J and its covariant
derivative along the geodesic depend continuously on both parameters. -/
theorem coefficient_cont (hs : IsCompact s) (hh : ContinuousOn h s) (p : M)
    (hc : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, γ (h z) t ∈ (extChartAt I₀ p).source)
    {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (γ (h z) t)}
    (hP : ∀ z ∈ s, Transport (x:=x) (I:=I₀) (γ (h z)) (P z))
    (h0 : ∀ z ∈ s, ∀ Z, P z 0 Z = Z)
    {J : EndField E M} (hJ : IsComplexField J)
    {A D : ℝ → ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x}
    (hA : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, ∀ X, P z t (A z t X) = J (γ (h z) t) (P z t X))
    (hD : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, ∀ X, P z t (D z t X) =
      nablaJ J (γ (h z) t) (P z t (h z)) (P z t X)) :
    ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) (s ×ˢ Icc 0 1) ∧
    ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) (s ×ˢ Icc 0 1) := by
  let τ := trivializationAt E (TangentSpace I₀) p
  let q (z : ℝ × ℝ) := γ (h z.1) z.2
  let L (z : ℝ × ℝ) : TangentSpace I₀ x →L[ℝ] E :=
    (τ.continuousLinearMapAt ℝ (q z)).comp (P z.1 z.2).toContinuousLinearMap
  let S := s ×ˢ Icc (0:ℝ) 1
  have hL : ContinuousOn L S :=
    continuousOn_clm_apply.mpr fun X => parallel_coord_cont hs hh p hc hP h0 X
  have hv : ContinuousOn (fun z => L z (h z.1)) S :=
    hL.clm_apply (hh.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have hq : ContinuousOn (fun z => extChartAt I₀ p (q z)) S :=
    (continuousOn_extChartAt p).comp (radial_cont hh) (fun z hz => hc _ hz.1 _ hz.2)
  have hinner (z : ℝ × ℝ) (hz : z ∈ S) (X Y : TangentSpace I₀ x) :
      ⟪X,Y⟫ = ⟪P z.1 z.2 X,P z.1 z.2 Y⟫ := by
    obtain ⟨W,hW⟩ := (hP _ hz.1 _ hz.2).1
    rw [hW,hW,W.inner_map_map]
  constructor
  · apply cont_inner_map
    intro X Y
    let f := fun (y:M) (V W : TangentSpace I₀ y) => ⟪J y V,W⟫
    let F := fun z => (extChartAt I₀ p (q z),L z X,L z Y)
    have hF : ContinuousOn F S := hq.prodMk
      ((hL.clm_apply continuousOn_const).prodMk (hL.clm_apply continuousOn_const))
    have hG : ContinuousOn (inPairChart E f p ∘ F) S := by
      intro z hz
      exact (smoothPair_j J hJ p (F z)
        ((extChartAt I₀ p).map_source (hc _ hz.1 _ hz.2))).continuousAt.comp_continuousWithinAt
          (hF z hz)
    refine hG.congr ?_
    intro z hz
    dsimp only [Function.comp_apply]
    rw [hinner z hz,hA _ hz.1 _ hz.2]
    exact (inPairChart_apply (f:=f) p (hc _ hz.1 _ hz.2) _ _).symm
  · apply cont_inner_map
    intro X Y
    let f := fun (y:M) (V W Z : TangentSpace I₀ y) => ⟪nablaJ J y V W,Z⟫
    let F := fun z => (extChartAt I₀ p (q z),L z (h z.1),L z X,L z Y)
    have hF : ContinuousOn F S := hq.prodMk (hv.prodMk
      ((hL.clm_apply continuousOn_const).prodMk (hL.clm_apply continuousOn_const)))
    have hG : ContinuousOn (inTripleChart E f p ∘ F) S := by
      intro z hz
      exact (smoothTriple_nablaJ J hJ p (F z)
        ((extChartAt I₀ p).map_source (hc _ hz.1 _ hz.2))).continuousAt.comp_continuousWithinAt
          (hF z hz)
    refine hG.congr ?_
    intro z hz
    dsimp only [Function.comp_apply]
    rw [hinner z hz,hD _ hz.1 _ hz.2]
    exact (inTripleChart_apply (f:=f) p (hc _ hz.1 _ hz.2) _ _ _).symm

end MAKH.Orbit
