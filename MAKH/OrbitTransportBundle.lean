module

public import MAKH.OrbitTransportMoving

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

/-- Continuity as a map to the tangent bundle, allowing the input tangent
vector to vary continuously. The time parameter has been set to one. -/
theorem parallel_cont (hs : IsCompact s) (hh : ContinuousOn h s) (p : M)
    (hc : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, γ (h z) t ∈ (extChartAt I₀ p).source)
    {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (γ (h z) t)}
    (hP : ∀ z ∈ s, Transport (x:=x) (I:=I₀) (γ (h z)) (P z))
    (h0 : ∀ z ∈ s, ∀ Z, P z 0 Z = Z)
    (X : ℝ → TangentSpace I₀ x) (hX : ContinuousOn X s) :
    ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ : TangentBundle I₀ M)) s := by
  let τ := trivializationAt E (TangentSpace I₀) p
  let q := fun z => γ (h z) 1
  let L (z : ℝ) : TangentSpace I₀ x →L[ℝ] E :=
    (τ.continuousLinearMapAt ℝ (q z)).comp (P z 1).toContinuousLinearMap
  have ht : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have he : Continuous (fun z : ℝ => (z,(1:ℝ))) := by fun_prop
  have hq : ContinuousOn q s := (radial_cont hh).comp he.continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hb z (hz : z ∈ s) : q z ∈ τ.baseSet := by simpa [τ,q] using hc z hz 1 ht
  have hL : ContinuousOn L s := by
    apply continuousOn_clm_apply.mpr
    intro Y
    exact (parallel_coord_cont hs hh p hc hP h0 Y).comp he.continuousOn (fun _ hz => ⟨hz,ht⟩)
  have hr := τ.continuousOn_symm.comp (hq.prodMk (hL.clm_apply hX))
    (fun z hz => ⟨hb _ hz,mem_univ _⟩)
  have hq' : (fun z => riemannianExp I₀ M x (h z)) = q :=
    funext fun _ => riemannianExp_def _ _
  change ContinuousOn (fun z => (⟨(fun w => riemannianExp I₀ M x (h w)) z,P z 1 (X z)⟩ : TangentBundle I₀ M)) s
  rw [hq']
  refine hr.congr ?_
  intro z hz
  have eq := τ.symmL_continuousLinearMapAt (R:=ℝ) (hb _ hz) (P z 1 (X z))
  rw [τ.symmL_apply (hb _ hz)] at eq
  exact congrArg (fun V => (⟨q z,V⟩ : TangentBundle I₀ M)) eq.symm

end MAKH.Orbit


