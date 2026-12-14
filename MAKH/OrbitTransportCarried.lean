module

public import MAKH.OrbitTransportPoint

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {φ F : M → ℝ} {b : ℝ}

theorem endpoint_isometry {x : M} {v : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)}
    {U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x}
    (hP : Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P)
    (hi : ∀ X, ‖U X‖ = ‖X‖) :
    ∃ D : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x v),
      ∀ X, D X = P 1 (U X) := by
  obtain ⟨Q,hQ⟩ := (hP 1 (right_mem_Icc.mpr zero_le_one)).1
  let L : TangentSpace I₀ x →ₗᵢ[ℝ] TangentSpace I₀ x := ⟨U.toLinearMap,hi⟩
  let W := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f:=L.toLinearMap) L.injective)
  rw [riemannianExp_def]
  exact ⟨W.trans Q,fun X => (hQ (U X)).symm⟩

/-- Use the common complex coordinates at the centre, without making a new
basis choice at the endpoint. The radial isometry intertwines the two J's. -/
theorem transported_matrix (hj : IsComplexField J) {hw : IsPositiveForm J ωg}
    {hχ : IsPositiveForm J χ} (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hs : solution n hw hχ φ F b) {ρ : M → ℝ} (hf : TwoPoint.HasDensity hw n φ ρ)
    {x : M} (S : E ≃ₗᵢ[ℝ] TangentSpace I₀ x)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, S (e (.inr i)) = J x (S (e (.inl i))))
    (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (hcoord : ∀ X, f (S X) = coordinates e X)
    {v : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)}
    {U : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x}
    (hP : Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P)
    (hi : ∀ X, ‖U X‖ = ‖X‖ ∧
      J (riemannianExp I₀ M x v) (P 1 (U X)) = P 1 (U (J x X))) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ A.det.re = ρ (riemannianExp I₀ M x v) ∧
      (∀ i j, A i j =
        let B := potentialForm φ (inFrame J) (atCenter ωg) (riemannianExp I₀ M x v)
        let R := fun X => P 1 (U (S X))
        (⟨B (R (e (.inl i))) (R (e (.inr j))), B (R (e (.inl i))) (R (e (.inl j)))⟩ : ℂ)) ∧
      ∀ X, let y := riemannianExp I₀ M x v
           let Z : TangentSpace I₀ y := P 1 (U X)
           2 * Paired.matVal A (f X) = 2 * ‖Z‖^2 + hessian I₀ φ y Z Z +
             hessian I₀ φ y (J y Z) (J y Z) + mvfderiv I₀ φ y (TwoPoint.raw J y Z Z) := by
  obtain ⟨D,hD⟩ := endpoint_isometry hP (U:=U) (fun X => (hi X).1)
  obtain ⟨A,hA,ha,ha',hq⟩ := point_matrix hj hg hs hf _ (S.trans D) e (by
    intro i
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,hD,hD,he,(hi _).2])
  refine ⟨A,hA,ha,?_,?_⟩
  · intro i j
    simpa only [LinearIsometryEquiv.trans_apply,hD] using ha' i j
  · intro X
    obtain ⟨X,rfl⟩ := S.surjective X
    rw [hcoord]
    simpa only [LinearIsometryEquiv.trans_apply,hD] using hq X

end MAKH.Orbit

