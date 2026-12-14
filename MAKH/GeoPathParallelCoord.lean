module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import MAKH.GeoPathContact
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


open MAKH.Riemannian

/-- The connection coefficient as read by TauCeti in a fixed chart. -/
def localConnection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (p : M) : M → E →L[ℝ] E →L[ℝ] E :=
  christoffelMap (Module.finBasis ℝ E)
    ((leviCivitaConnection 𝓘(ℝ,E) M).isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).baseSet))

theorem localConnection_cont (p : M) :
    ContinuousAt (localConnection E p) p := by
  let e := trivializationAt E (TangentSpace I₀) p
  have := (leviCivitaConnection I₀ M).contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I₀ : M → Type _) I₀ := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I₀ : M → Type _) I₀)
  have hΓ : ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (localConnection E p) p :=
    (contMDiffOn_christoffelMap (n:=∞) (Module.finBasis ℝ E)
      ((leviCivitaConnection I₀ M).isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) p))
  exact hΓ.continuousAt

variable {γ : ℝ → M} {t : ℝ}

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem base_coord_deriv (p : M) (hp : γ t ∈ (extChartAt I₀ p).source)
    (hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t) :
    HasDerivAt (extChartAt I₀ p ∘ γ)
      ((trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
        (curveVelocity I₀ γ t)) t := by
  have hx : γ t ∈ (trivializationAt E (TangentSpace I₀) p).baseSet := by simpa using hp
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
    TangentBundle.trivializationAt_apply_tangentCoordChange]
  exact (hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp hp

theorem parallel_coord_deriv (p : M) (hp : γ t ∈ (extChartAt I₀ p).source)
    (hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t)
    (W : ∀ s, TangentSpace I₀ (γ s))
    (hW : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t)
    (hz : alongCurve (leviCivitaConnection I₀ M) γ W t = 0) :
    HasDerivAt (sectionCoord ℝ (F:=E) γ W p)
      (-(localConnection E p (γ t) (sectionCoord ℝ (F:=E) γ W p t)
        (deriv (extChartAt I₀ p ∘ γ) t))) t := by
  let e := trivializationAt E (TangentSpace I₀) p
  have hx : γ t ∈ e.baseSet := by simpa [e] using hp
  have hread := symmL_alongCurveInChartWithin (leviCivitaConnection I₀ M) γ W hx
    (hγ.mdifferentiableWithinAt (s:=univ))
    (differentiableWithinAt_sectionCoord γ W hW.mdifferentiableWithinAt
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ t)))
  rw [alongCurveWithin_univ,hz] at hread
  have he := congrArg (e.continuousLinearMapAt ℝ (γ t)) hread
  rw [e.continuousLinearMapAt_symmL hx, map_zero, alongCurveInChartWithin_apply] at he
  simp only [derivWithin_univ] at he
  rw [← show deriv (sectionCoord ℝ (F:=E) γ W p) t =
    -(localConnection E p (γ t) (sectionCoord ℝ (F:=E) γ W p t)
      (deriv (extChartAt I₀ p ∘ γ) t)) from eq_neg_of_add_eq_zero_left he]
  exact (differentiableAt_sectionCoord γ W hW hx).hasDerivAt


omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem chart_recovers (p : M) {x : M} (hx : x ∈ (extChartAt I₀ p).source)
    (Z : TangentSpace I₀ x) :
    chartTangent p (extChartAt I₀ p x)
      ((trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x Z) = Z := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I₀) p).baseSet := by simpa using hx
  have h := (trivializationAt E (TangentSpace I₀) p).symmL_continuousLinearMapAt (R:=ℝ) hx' Z
  rw [TangentBundle.symmL_trivializationAt (by simpa using hx),
    mfderivWithin_of_mem_nhds (by simp [mfld_simps])] at h
  exact h

end MAKH.GeoPath
