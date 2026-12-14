module
public import MAKH.OrbitTransportPoint
public import MAKH.CTWSolveGeometry

@[expose] public section
noncomputable section

open Bundle Manifold TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable {J : EndField E M} {n : ℕ}
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

/-- The actual complex Hessian, with both entries in the tangent space,
rather than the auxiliary Euclidean inner product of a coordinate domain. -/
def tangentComplexHessian (J : EndField E M) (φ : M → ℝ) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  CTW.direction (E:=E) (inFrame J p) (localPotential E φ p) (chartAt E p p)

def canonicalLaplacian (J : EndField E M) (φ : M → ℝ) (p : M) : ℝ :=
  complexTrace (J p) (tangentComplexHessian J φ p)

def driftTensor (J : EndField E M) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p :=
  Chart.driftMap (E:=E) (chartGamma E p) (inFrame J p) (chartAt E p p)

/-- Symmetric polarization of the diagonal vector in the real projection. -/
def polarDrift (J : EndField E M) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p :=
  (2:ℝ)⁻¹ • (driftTensor J p + (driftTensor J p).flip)

def driftVector (J : EndField E M) (p : M) : TangentSpace I₀ p :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I₀ p)
  (4:ℝ)⁻¹ • ∑ i, polarDrift J p (b i) (b i)

theorem polarDrift_diag (J : EndField E M) (p : M) (X : TangentSpace I₀ p) :
    polarDrift J p X X = TwoPoint.raw J p X X := by
  change (2:ℝ)⁻¹ • (TwoPoint.raw J p X X + TwoPoint.raw J p X X) = _
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem driftVector_trace (J : EndField E M) (p : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I₀ p)) :
    driftVector J p = (4:ℝ)⁻¹ • ∑ i, polarDrift J p (b i) (b i) := by
  exact congrArg ((4:ℝ)⁻¹ • ·) (Chart.trace_bilinear (polarDrift J p) (stdOrthonormalBasis ℝ (TangentSpace I₀ p)) b)

theorem driftVector_adapted (hJ : IsComplexField J) (p : M)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I₀ p))
    (he : ∀ i, e (.inr i) = J p (e (.inl i))) :
    driftVector J p = (2:ℝ)⁻¹ • ∑ i, TwoPoint.raw J p (e (.inl i)) (e (.inl i)) := by
  have he' (X : TangentSpace I₀ p) :
      TwoPoint.raw J p (J p X) (J p X) = TwoPoint.raw J p X X := by
    erw [← Orbit.complex_at_centre J p X]
    exact Chart.drift_J (chartGamma E p) (frame_square hJ p (mem_extChartAt_target p)) X
  rw [driftVector_trace J p e,Fintype.sum_sum_type]
  simp_rw [polarDrift_diag,he,he']
  rw [← two_smul ℝ,smul_smul]
  congr 1
  norm_num

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem tangentComplexHessian_type (hJ : IsComplexField J) (φ : M → ℝ) (p : M)
    (X Y : TangentSpace I₀ p) :
    tangentComplexHessian J φ p (J p X) (J p Y) = tangentComplexHessian J φ p X Y := by
  erw [← Orbit.complex_at_centre J p X,← Orbit.complex_at_centre J p Y]
  exact CTW.direction_type _ (frame_square hJ p (mem_extChartAt_target p)) _ _

theorem real_projection_at {φ : M → ℝ} {p : M} (hJ : IsComplexField J)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ p) (X : TangentSpace I₀ p) :
    tangentComplexHessian J φ p X (J p X) =
      (hessian I₀ φ p X X + hessian I₀ φ p (J p X) (J p X) +
        mvfderiv I₀ φ p (TwoPoint.raw J p X X))/2 := by
  have hu : ContDiffAt ℝ 2 (localPotential E φ p) (chartAt E p p) :=
    scalar_contDiff_coordinates hφ
  have h := Chart.complexHessian_diag (u:=localPotential E φ p)
    (frame_square hJ p (mem_extChartAt_target p)) X
  rw [Chart.ddc_diag (chartGamma_symm p) (frame_square hJ p (mem_extChartAt_target p))
    hu (frame_differentiable hJ p)] at h
  erw [CTW.hessian_in_chart hφ,CTW.hessian_in_chart hφ,
    scalar_derivative_coordinates (hφ.mdifferentiableAt (by decide)) (TwoPoint.raw J p X X),
    ← Orbit.complex_at_centre J p X]
  change CTW.direction (inFrame J p) (localPotential E φ p) (chartAt E p p) X _ = _
  rw [CTW.direction_apply]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  exact h

set_option maxHeartbeats 750000

/-- The complex trace in an adapted orthonormal frame is the half
Laplace–Beltrami operator plus the contraction with the intrinsic drift. -/
theorem canonical_eq_div_grad {φ : M → ℝ} {p : M} (hJ : IsComplexField J)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ p)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I₀ p))
    (he : ∀ i, e (.inr i) = J p (e (.inl i))) :
    canonicalLaplacian J φ p = divergence I₀ (mgradient I₀ φ) p / 2 +
      mvfderiv I₀ φ p (driftVector J p) := by
  rw [canonicalLaplacian,complexTrace_adapted _ _ (tangentComplexHessian_type hJ φ p) e he,
    ← laplaceBeltrami_def,laplaceBeltrami_eq_sum_hessian I₀ φ p e,Fintype.sum_sum_type,
    driftVector_adapted hJ p e he,map_smul,map_sum,smul_eq_mul]
  simp_rw [real_projection_at hJ hφ,he]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib]
  ring

/-- Simultaneous trace formulas relative to arbitrary real and unitary
frames of the actual bundle metric, for each C² potential. -/
theorem hermitian_laplace {ωg : TwoField E M} (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {φ : M → ℝ} {p : M} (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ p) :
    canonicalLaplacian J φ p = divergence I₀ (mgradient I₀ φ) p / 2 +
      mvfderiv I₀ φ p (driftVector J p) ∧
    (∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I₀ p)),
      driftVector J p = (4:ℝ)⁻¹ • ∑ i, polarDrift J p (b i) (b i)) ∧
    ∀ (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ (TangentSpace I₀ p)),
      (∀ i, e (.inr i) = J p (e (.inl i))) →
      driftVector J p = (2:ℝ)⁻¹ • ∑ i, TwoPoint.raw J p (e (.inl i)) (e (.inl i)) := by
  have hj (X : TangentSpace I₀ p) : ‖J p X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hJ.2,map_neg,
      hw.2.1,neg_neg]
  obtain ⟨e,he⟩ := exists_adapted (J p) (hJ.2 p) hj hd
  exact ⟨canonical_eq_div_grad hJ hφ e he,fun {_} _ b => driftVector_trace J p b,
    driftVector_adapted hJ p⟩

end MAKH.Intrinsic
