module

public import MAKH.OrbitTransportFrame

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

/-- Joint continuity of the parallel translations in a fixed trivialization. -/
theorem parallel_coord_cont (hs : IsCompact s) (hh : ContinuousOn h s) (p : M)
    (hc : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, γ (h z) t ∈ (extChartAt I₀ p).source)
    {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (γ (h z) t)}
    (hP : ∀ z ∈ s, Transport (x:=x) (I:=I₀) (γ (h z)) (P z))
    (h0 : ∀ z ∈ s, ∀ Z, P z 0 Z = Z) (X : TangentSpace I₀ x) :
    ContinuousOn (fun z : ℝ × ℝ =>
      (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ
        (γ (h z.1) z.2) (P z.1 z.2 X)) (s ×ˢ Icc 0 1) := by
  let τ := trivializationAt E (TangentSpace I₀) p
  let Y := fun z t => τ.continuousLinearMapAt ℝ (γ (h z) t) (P z t X)
  let U := fun z t => deriv (extChartAt I₀ p ∘ γ (h z)) t
  let A := fun z t => -(localConnection E p (γ (h z) t)).flip (U z t)
  have hΓ : ContinuousOn (fun z : ℝ × ℝ => localConnection E p (γ (h z.1) z.2))
      (s ×ˢ Icc 0 1) :=
    (connection_cont_on p).comp (radial_cont hh) (fun z hz => hc z.1 hz.1 z.2 hz.2)
  have hA : ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) (s ×ˢ Icc 0 1) := by
    apply continuousOn_clm_apply.mpr
    intro W
    exact ((hΓ.clm_apply (continuousOn_const (c:=W))).clm_apply (radial_in_chart hh p hc)).neg
  refine family_ode hs (Y:=Y) hA ?_ ?_
  · intro z hz t ht
    obtain ⟨ha,hb⟩ := (hP z hz t ht).2 X
    have hd := parallel_coord_deriv p (hc z hz t ht) (radial_md x (h z) t)
      (fun t => P z t X) (ha.mdifferentiableAt (by simp)) hb
    have he : sectionCoord ℝ (F:=E) (γ (h z)) (fun t => P z t X) p = Y z := by
      funext a
      rw [sectionCoord_apply]
    rw [he] at hd
    exact hd.hasDerivWithinAt
  · have he {q : M} (W : TangentSpace I₀ q) (hq : q = x) (hw : W = X) :
        τ.continuousLinearMapAt ℝ q W = τ.continuousLinearMapAt ℝ x X := by
      subst q;rw [hw]
    intro z hz u hu
    exact (he _ (maximalGeodesic_zero _ _) (h0 z hz X)).trans
      (he _ (maximalGeodesic_zero _ _) (h0 u hu X)).symm

end MAKH.Orbit
