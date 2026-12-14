module

public import MAKH.TwoPointFrame

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open MAKH.Chart Matrix
local notation "V" => EuclideanSpace ℂ (Fin n)

namespace Frame

def adapted (e : Frame n E) (j : EndField E M) (ωg : TwoField E M) (x : M) :=
  e.unitary (inFrame j x (chartAt E x x)) (atCenter ωg x)

def D (e : Frame n E) (φ : M → ℝ) (x : M) (X : V) :=
  fderiv ℝ (localPotential E φ x) (chartAt E x x) (e.vec X)

def H (e : Frame n E) (φ : M → ℝ) (x : M) (X : V) :=
  realHessian e.Γ (localPotential E φ x) (chartAt E x x) (e.vec X) (e.vec X)

def Z (e : Frame n E) (j : EndField E M) (x : M) (X : V) : V :=
  WithLp.toLp 2 (e.encode (e.scale.symm (drift e.Γ (inFrame j x) (chartAt E x x) (e.vec X))))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem vec_Z (e : Frame n E) (j : EndField E M) (x : M) (X : V) :
    e.vec (e.Z j x X) = drift e.Γ (inFrame j x) (chartAt E x x) (e.vec X) := by
  simp [vec,Z]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem D_zero (e : Frame n E) (φ : M → ℝ) (x : M) : e.D φ x 0 = 0 := by
  simp [D,vec_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem H_zero (e : Frame n E) (φ : M → ℝ) (x : M) : e.H φ x 0 = 0 := by
  simp [H,realHessian,vec_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem H_neg (e : Frame n E) (φ : M → ℝ) (x : M) (X : V) :
    e.H φ x (-X) = e.H φ x X := by
  simp [H,realHessian,vec_neg]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem DZ_zero (e : Frame n E) (φ : M → ℝ) (j : EndField E M) (x : M) :
    e.D φ x (e.Z j x 0) = 0 := by
  rw [D,vec_Z,vec_zero]
  simp [drift,covJ]

/-- Every adapted coordinate frame at a point of an actual solution
produces a positive definite matrix, its correct determinant and the
projection with the covariant first-order term. -/
theorem projection {φ F f : M → ℝ} {b : ℝ}
    (hj : IsComplexField j) {hw : IsPositiveForm j ωg} {hχ : IsPositiveForm j χ}
    (hs : solution n hw hχ φ F b) (hf : HasDensity hw n φ f) {x : M}
    {e : Frame n E} (he : e.adapted j ωg x) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ A.det.re = f x ∧
      ∀ X : V, 2*val A X = 2*‖X‖^2 + e.H φ x X + e.H φ x (J X) + e.D φ x (e.Z j x X) := by
  have hu : ContDiffAt ℝ 2 (localPotential E φ x) (chartAt E x x) := by
    have h := hs.1 x
    rw [contMDiffAt_iff_source] at h
    have hr : Set.range 𝓘(ℝ,E) = Set.univ := by simp
    rw [hr,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at h
    exact h
  let z := chartAt E x x
  let I₀ := inFrame j x z
  let w := atCenter ωg x
  let B := potentialForm φ (inFrame j) (atCenter ωg) x
  have hJ := frame_square hj x (mem_extChartAt_target x)
  have hsk := center_skew hw x
  have ht := center_type hw x
  have hB := potentialForm_skew φ (inFrame j) (atCenter ωg) x hsk
  have hT := potentialForm_type φ (inFrame j) (atCenter ωg) x hJ ht
  have ho := frameJ_orthogonal I₀ hJ w hsk e.scale he.1
  have hI : frameMatrix I₀ w e.scale e.basis = 1 := by
    rw [frameMatrix,pull_metric I₀ w ht e.scale he.1,fundamental_matrix _ ho _ he.2.1]
  refine ⟨frameMatrix I₀ B e.scale e.basis,
    frameMatrix_posDef _ hJ _ hB hT _ _ he.2.1 (hs.2.2.1 x),?_,?_⟩
  · have hdet := (realWedge_equation I₀ hJ B hB hT e.scale e.basis he.2.1
      (hs.2.2.1 x) w hsk ht (center_positive hw x) (f x)).mp (hf x).2
    rw [hdet,hI,det_one,mul_one,Complex.ofReal_re]
  intro X
  have hh := frameMatrix_eval I₀ hJ B hT e.scale e.basis he.2.1
    (e.encode.symm X.ofLp) (e.encode.symm X.ofLp)
  rw [encode_vec] at hh
  have hval : val (frameMatrix I₀ B e.scale e.basis) X = B (e.vec X) (I₀ (e.vec X)) :=
    congrArg Complex.re hh
  rw [hval]
  unfold B I₀
  rw [potentialForm_apply,D,vec_Z,H,H,vec_J hJ hsk he,← vec_norm hJ hsk ht he]
  exact real_projection he.2.2 hJ hu (frame_differentiable hj x)
    (fun X Y => w X Y) (e.vec X)

end Frame
end MAKH.TwoPoint

