module

public import MAKH.MaxBasePairs
public import MAKH.GeoPathParallelLip

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

open FiberBundle

/-- The Christoffel map for the connection along a curve and the one
obtained by raising the Koszul formula agree in the centre chart.
The convention for the two argument slots is reversed. -/
theorem connection_center (x : M) (X Y : E) :
    localConnection E x x Y X = chartGamma E x X Y := by
  let V := FiberBundle.extend (E := (TangentSpace I₀ : M → Type _)) E
    (show TangentSpace I₀ x from X)
  let W := FiberBundle.extend (E := (TangentSpace I₀ : M → Type _)) E
    (show TangentSpace I₀ x from Y)
  have hV : MDifferentiableAt I₀ (I₀).tangent (fun t => (⟨t,V t⟩ : TangentBundle I₀ M)) x := mdifferentiableAt_extend _ _ _
  have hW : MDifferentiableAt I₀ (I₀).tangent (fun t => (⟨t,W t⟩ : TangentBundle I₀ M)) x := mdifferentiableAt_extend _ _ _
  have hVX : V x = X := extend_apply_self _ _
  have hWY : W x = Y := extend_apply_self _ _
  have hc : vectorCoordinates x W =ᶠ[𝓝 (extChartAt I₀ x x)] fun _ => Y := by
    filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x] with z hz
    apply (chartTangent_invertible x hz).injective
    rw [chartTangent_vectorCoordinates x hz W]
    let q := (extChartAt I₀ x).symm z
    have hs : q ∈ (chartAt E x).source := by
      simpa only [q,extChartAt_source] using (extChartAt I₀ x).map_target hz
    have ht : q ∈ (trivializationAt E (TangentSpace I₀) x).baseSet := by simpa using hs
    unfold W
    rw [extend_eq_trivializationAt_symm]
    change (trivializationAt E (TangentSpace I₀) x).symm q Y = chartTangent x z Y
    erw [← Bundle.Trivialization.symmL_apply (R:=ℝ) _ ht,
      TangentBundle.symmL_trivializationAt hs, mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
    unfold q
    rw [(extChartAt I₀ x).right_inv hz]
    rfl
  have he := leviCivita_chartMetric hV hW
  erw [Chart.nabla,hc.fderiv_eq, fderiv_const_apply, zero_apply,zero_add,vectorCoordinates_self,
    vectorCoordinates_self,hVX,hWY] at he
  have : IsManifold I₀ (minSmoothness ℝ 2) M := IsManifold.of_le (n:=∞) (by simp)
  exact (covariantDerivative_extend_eq_christoffelMap (cov:=leviCivitaConnection I₀ M)
    (Module.finBasis ℝ E) (x:=x) X Y).symm.trans he

end MAKH.GeoPath




