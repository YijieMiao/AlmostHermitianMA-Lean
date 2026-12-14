module

public import MAKH.OrbitTransportLift

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- Joint horizontal and vertical differential at the orbit endpoint,
in the very same parallel frame as the corrected unitary transport. -/
theorem affine_blocks [CompactSpace M] [IsRiemannianManifold I₀ M] :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {x : M} {X : TangentSpace I₀ x}
    {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (_hF : Accel.Radial (x:=x) X F)
    (v H : TangentSpace I₀ x), ‖v‖ < r →
    ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)},
    Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P →
    (∀ Z, P 0 Z = Z) →
    let Y : TangentSpace I₀ (riemannianExp I₀ M x v) :=
      curveVelocity I₀ (fun s => riemannianExp I₀ M (maximalGeodesic I₀ M x X s) (F s (v+s • H))) 0
    let Z : TangentSpace I₀ (riemannianExp I₀ M x v) := P 1 (X + H)
    ‖Y - Z‖ ≤ C * ‖v‖^2 * (‖X‖ + ‖H‖) := by
  obtain ⟨C,r,hC,hr,_,hb⟩ := uniform_blocks (I:=I₀) (M:=M)
  have aux (a : ℝ → M) (u : ∀ s, TangentSpace I₀ (a s))
      (ha : ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞ (fun s => TotalSpace.mk' E (a s) (u s)) 0)
      {x : M} (v X H : TangentSpace I₀ x) (hx : a 0 = x) (hv : u 0 = v)
      (hX : curveVelocity I₀ a 0 = X)
      (hH : alongCurve (leviCivitaConnection I₀ M) a u 0 = H) (hs : ‖v‖ < r)
      {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)}
      (hP : Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P)
      (h0 : ∀ Z, P 0 Z = Z) :
      let Y : TangentSpace I₀ (riemannianExp I₀ M x v) :=
        curveVelocity I₀ (fun s => riemannianExp I₀ M (a s) (u s)) 0
      let Z : TangentSpace I₀ (riemannianExp I₀ M x v) := P 1 (X + H)
      ‖Y - Z‖ ≤ C * ‖v‖^2 * (‖X‖ + ‖H‖) := by
    subst x;subst v;subst X;subst H
    exact hb a u hs ha P hP h0
  refine ⟨C,r,hC,hr,?_⟩
  intro x X F hF v H hs P hP h0
  obtain ⟨ha,hx,hX,hv,hH⟩ := lifted_affine hF v H
  exact aux (maximalGeodesic I₀ M x X) (fun s => F s (v+s • H)) ha v X H hx hv hX hH hs hP h0

end MAKH.Orbit


