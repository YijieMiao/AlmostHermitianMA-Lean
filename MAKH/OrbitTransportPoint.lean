module

public import MAKH.OrbitTransportBasis
public import MAKH.OrbitTransportTensor
public import MAKH.TwoPointMetric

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

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem complex_at_centre (J : EndField E M) (y : M) (X : TangentSpace I₀ y) :
    inFrame J y (chartAt E y y) X = J y X := by
  have ht (V : TangentSpace I₀ y) : chartTangent y (extChartAt I₀ y y) V = V := by
    have h := chart_recovers y (mem_extChartAt_source (I:=I₀) y) V
    rw [continuousLinearMapAt_trivializationAt_self] at h
    exact h
  have aux {p : M} {V : TangentSpace I₀ p} (hp : p = y) (hv : V = X) : J p V = J y X := by
    subst p;rw [hv]
  exact (ht _).symm.trans ((frame_intertwines J y (mem_extChartAt_target y) X).trans
    (aux (extChartAt_to_inv y) (ht X)))

theorem form_diagonal (hj : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (y : M) (X : TangentSpace I₀ y) :
    2 * potentialForm φ (inFrame J) (atCenter ωg) y X (inFrame J y (chartAt E y y) X) =
      2 * ‖X‖^2 + hessian I₀ φ y X X + hessian I₀ φ y (J y X) (J y X) +
        mvfderiv I₀ φ y (TwoPoint.raw J y X X) := by
  let z := chartAt E y y
  have hu : ContDiffAt ℝ 2 (localPotential E φ y) z :=
    (chartAt E y).open_target.contDiffOn_iff.mp
      (potential_smoothOn hφ y subset_rfl) (mem_chart_target E y)
  have hh (U : TangentSpace I₀ y) :
      Chart.realHessian (chartGamma E y) (localPotential E φ y) z U U = hessian I₀ φ y U U :=
    (chart_jet hφ U).2.symm.trans (along_geodesic hφ U).2
  have hd (U : TangentSpace I₀ y) :
      fderiv ℝ (localPotential E φ y) z U = mvfderiv I₀ φ y U :=
    (chart_jet hφ U).1.symm.trans (along_geodesic hφ U).1
  erw [potentialForm_apply,Chart.real_projection (chartGamma_symm y)
    (frame_square hj y (mem_extChartAt_target y)) hu (frame_differentiable hj y)
      (fun U V => atCenter ωg y U V),center_metric J ωg hg,complex_at_centre]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (_ + ·) (hh X)) (hh (J y X))) (hd (TwoPoint.raw J y X X))

/-- The matrix in each transported frame has the prescribed density,
explicit entries, and the real covariant projection with drift. -/
theorem point_matrix (hj : IsComplexField J) {hw : IsPositiveForm J ωg}
    {hχ : IsPositiveForm J χ} (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hs : solution n hw hχ φ F b) {ρ : M → ℝ} (hf : TwoPoint.HasDensity hw n φ ρ)
    (y : M) (S : E ≃ₗᵢ[ℝ] TangentSpace I₀ y)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, S (e (.inr i)) = J y (S (e (.inl i)))) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ A.det.re = ρ y ∧
      (∀ i j, A i j =
        let B := potentialForm φ (inFrame J) (atCenter ωg) y
        (⟨B (S (e (.inl i))) (S (e (.inr j))), B (S (e (.inl i))) (S (e (.inl j)))⟩ : ℂ)) ∧
      ∀ X, 2 * Paired.matVal A (coordinates e X) = 2 * ‖S X‖^2 + hessian I₀ φ y (S X) (S X) +
        hessian I₀ φ y (J y (S X)) (J y (S X)) + mvfderiv I₀ φ y (TwoPoint.raw J y (S X) (S X)) := by
  let j := inFrame J y (chartAt E y y)
  let w := atCenter ωg y
  let B := potentialForm φ (inFrame J) (atCenter ωg) y
  let T : E ≃L[ℝ] E := S.toContinuousLinearEquiv
  have hJ := frame_square hj y (mem_extChartAt_target y)
  have hsk := center_skew hw y
  have ht := center_type hw y
  have hB := potentialForm_skew φ (inFrame J) (atCenter ωg) y hsk
  have hT := potentialForm_type φ (inFrame J) (atCenter ωg) y hJ ht
  have hb (i) : e (.inr i) = frameJ T j (e (.inl i)) := by
    apply T.injective
    rw [frameJ_apply]
    exact (he i).trans (complex_at_centre J y _).symm
  have hmetric (X Y) : w (T X) (j (T Y)) = ⟪X,Y⟫ :=
    (TwoPoint.center_bilinear hg y (S X) (S Y)).trans (S.inner_map_map _ _)
  have ho := frameJ_orthogonal j hJ w hsk T hmetric
  have hI : frameMatrix j w T e = 1 := by
    rw [frameMatrix,pull_metric j w ht T hmetric,fundamental_matrix _ ho _ hb]
  refine ⟨frameMatrix j B T e,
    frameMatrix_posDef _ hJ _ hB hT _ _ hb (hs.2.2.1 y),?_,?_,?_⟩
  · have hdet := (realWedge_equation j hJ B hB hT T e hb
      (hs.2.2.1 y) w hsk ht (center_positive hw y) (ρ y)).mp (hf y).2
    rw [hdet,hI,Matrix.det_one,mul_one,Complex.ofReal_re]
  · intro i k
    change (⟨B (T (e (.inl i))) (T (frameJ T j (e (.inl k)))),
      B (T (e (.inl i))) (T (e (.inl k)))⟩ : ℂ) = _
    rw [← hb]
    rfl
  · intro X
    have he' : Paired.matVal (frameMatrix j B T e) (coordinates e X) = B (T X) (j (T X)) :=
      congrArg Complex.re (frameMatrix_eval j hJ B hT T e hb X X)
    rw [he']
    exact form_diagonal hj hg hs.1 y (S X)

end MAKH.Orbit

