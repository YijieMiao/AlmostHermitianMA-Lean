module

public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


/-- Boundary term in the first variation of energy, written intrinsically to
avoid identifying tangent spaces at nearby but unequal points. -/
def pairing (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (F : ℝ → ℝ → M) (s t : ℝ) : ℝ :=
  inner ℝ (curveVelocity I (fun q ↦ F q t) s) (curveVelocity I (F s) t)

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- For an endpoint moving geodesically, differentiating the boundary term
gives the boundary pairing of the Jacobi field and its covariant derivative. -/
theorem derivative_pairing {F : ℝ → ℝ → M} {s t : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (s,t))
    (h0 : acceleration (leviCivitaConnection I M) (fun q ↦ F q t) s = 0) :
    HasDerivAt (fun q ↦ pairing I F q t)
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F s)
        (fun r ↦ curveVelocity I (fun q ↦ F q r) s) t)
        (curveVelocity I (fun q ↦ F q t) s)) s := by
  let γ : ℝ → M := fun q ↦ F q t
  let W : ∀ q, TangentSpace I (γ q) := fun q ↦ curveVelocity I (F q) t
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ s :=
    (hF.comp s (contDiff_prodMk_left t).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hV : ContMDiffAt 𝓘(ℝ) I.tangent 1
      (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocity I γ q)) s :=
    (hF.contMDiffAt_curveVelocity_fst (f:=F) (m:=1) (by simp)).comp s
      (contDiff_prodMk_left t).contMDiff.contMDiffAt
  have hW : ContMDiffAt 𝓘(ℝ) I.tangent 1
      (fun q ↦ TotalSpace.mk' E (γ q) (W q)) s :=
    hF.contMDiffAt_curveVelocity_snd_slice (f:=F) (by simp)
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
  have hd := (isMetricCompatible_leviCivitaConnection (I:=I) (M:=M)).hasDerivAt_inner_alongCurve
    hγ (differentiableAt_sectionCoord γ (curveVelocity I γ) (hV.mdifferentiableAt one_ne_zero) hx)
    (differentiableAt_sectionCoord γ W (hW.mdifferentiableAt one_ne_zero) hx)
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n:=∞) (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  have hcomm := alongCurve_curveVelocity_comm _ htor (f:=F) (u:=s) (v:=t)
    (hF.of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp))
  change acceleration _ γ s = 0 at h0
  rw [acceleration_def] at h0
  rw [h0, inner_zero_left, zero_add] at hd
  rw [hcomm, real_inner_comm]
  exact hd

end MAKH.GeoPath
