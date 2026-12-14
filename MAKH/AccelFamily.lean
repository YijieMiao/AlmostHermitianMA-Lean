module
public import MAKH.AccelActual
public import MAKH.OrbitTransportInverse
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- The acceleration field is continuous on an orbit. No regularity
of the family of parallel inverses is required. -/
theorem field_cont {x : M} {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (p : M) (hx : x ∈ (extChartAt I₀ p).source) (hp : Radial (x:=x) X P)
    {s : Set ℝ} {V H : ℝ → TangentSpace I₀ x}
    (hv : ContinuousOn V s) (hh : ContinuousOn H s)
    (hy : ∀ z ∈ s, riemannianExp I₀ M x (V z) ∈ (extChartAt I₀ p).source) :
    ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,
      acceleration (leviCivitaConnection I₀ M) (endpoint x X P (V z) (H z)) 0⟩ :
        TangentBundle I₀ M)) s := by
  let e := trivializationAt E (TangentSpace I₀) p
  let T := e.continuousLinearMapAt ℝ x
  let a := extChartAt I₀ p
  let F := form (a ∘ geom E p) (coeff E p)
  let u := fun z => ((a x,T (V z)),T X,T (H z))
  let y := fun z => maximalGeodesic I₀ M x (V z) 1
  have hu : ContinuousOn u s :=
    (continuousOn_const.prodMk (T.continuous.comp_continuousOn hv)).prodMk
      (continuousOn_const.prodMk (T.continuous.comp_continuousOn hh))
  have hF : ContinuousOn (F ∘ u) s := by
    intro z hz
    have hy' : geom E p (u z).1 ∈ a.source := by
      change geom E p (a x,T (V z)) ∈ a.source
      rw [geom_read p hx];exact hy z hz
    exact (form_smooth (z:=u z) (exp_smooth p (a.map_source hx) hy')
      (coeff_smooth p (a.map_source hx))
      (coeff_smooth p (a.map_source hy'))).continuousAt.comp_continuousWithinAt (hu z hz)
  have hc : ContinuousOn y s := by
    have he : y = riemannianExp I₀ M x ∘ V :=
      funext fun z => (riemannianExp_def x (V z)).symm
    rw [he]
    exact (Orbit.radial_contMDiff x).continuous.comp_continuousOn hv
  have ht z (hz : z ∈ s) : y z ∈ e.baseSet := by
    have he : y z = riemannianExp I₀ M x (V z) := (riemannianExp_def x (V z)).symm
    rw [he]; simpa [e] using hy z hz
  have hb := e.toOpenPartialHomeomorph.continuousOn_symm.comp (hc.prodMk hF)
    (fun z hz => e.mem_target.mpr (ht z hz))
  apply hb.congr
  intro z hz
  let Z : TangentSpace I₀ (y z) :=
    acceleration (leviCivitaConnection I₀ M) (endpoint x X P (V z) (H z)) 0
  have he : e.continuousLinearMapAt ℝ (y z) Z = F (u z) := by
    obtain ⟨_,h₀,hacc⟩ := actual p hx hp (V z) (H z) (hy z hz)
    have hd {y' : M} (W : TangentSpace I₀ y') (h : y' = y z) (hW : W = Z) :
        e.continuousLinearMapAt ℝ y' W = e.continuousLinearMapAt ℝ (y z) Z := by
      subst y';rw [hW]
    exact (hd _ (h₀.trans (riemannianExp_def _ _)) rfl).symm.trans hacc
  change (⟨y z,Z⟩ : TangentBundle I₀ M) =
    e.toOpenPartialHomeomorph.symm (y z,F (u z))
  rw [← he,← e.mk_symm (ht z hz),← e.symmL_apply (R:=ℝ) (ht z hz),
    e.symmL_continuousLinearMapAt (ht z hz)]

end MAKH.Accel
