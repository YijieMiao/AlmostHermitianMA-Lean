module
import MAKH
open MAKH.GeoPath
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
example [CompactSpace M] :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    (∀ x : M, ∀ v : TangentSpace I x, ‖v‖ < ρ →
      ∃ P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (maximalGeodesic I M x v t),
        Transport (x:=x) (I:=I) (maximalGeodesic I M x v) P ∧ (∀ Z, P 0 Z = Z)) ∧
    ∀ (a : ℝ → M) (v : ∀ s, TangentSpace I (a s)), ‖v 0‖ < ρ →
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0 →
      ∀ P : ∀ t, TangentSpace I (a 0) →ₗ[ℝ] TangentSpace I
        (maximalGeodesic I M (a 0) (v 0) t),
      Transport (I:=I) (x:=a 0) (maximalGeodesic I M (a 0) (v 0)) P →
      (∀ Z, P 0 Z = Z) →
      let X := curveVelocity I a 0
      let Y := alongCurve (leviCivitaConnection I M) a v 0
      let Z : TangentSpace I (riemannianExp I M (a 0) (v 0)) := P 1 (X + Y)
      ‖curveVelocity I (fun s ↦ riemannianExp I M (a s) (v s)) 0 - Z‖ ≤
        C*‖v 0‖^2*(‖X‖ + ‖Y‖) :=
  uniform_blocks
