module

public import MAKH.ViscInteriorMean
public import MAKH.ViscInteriorSep

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open InnerProductSpace MAKH.Frozen Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d]

omit [FiniteDimensional ℝ V] in
private theorem pullback_snd (T : V ≃L[ℝ] V) (P : V → ℝ) (y : V)
    (hP : ContDiffAt ℝ 2 P (T y)) (v : V) :
    fderiv ℝ (fderiv ℝ (P ∘ T)) y v v =
      fderiv ℝ (fderiv ℝ P) (T y) (T v) (T v) := by
  have he : fderiv ℝ (P ∘ T) =ᶠ[𝓝 y] fun z =>
      (fderiv ℝ P (T z)).comp T.toContinuousLinearMap := by
    filter_upwards [T.continuous.continuousAt.eventually (hP.eventually (by simp))] with z hz
    rw [fderiv_comp z (hz.differentiableAt (by simp)) T.differentiableAt, T.hasFDerivAt.fderiv]
  let L := (ContinuousLinearMap.compL ℝ V V ℝ).flip T.toContinuousLinearMap
  have hd := L.hasFDerivAt.comp y
    (((hP.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp y
      T.toContinuousLinearMap.hasFDerivAt)
  rw [he.fderiv_eq]
  change fderiv ℝ (L ∘ (fderiv ℝ P ∘ T)) y v v = _
  rw [hd.fderiv]
  rfl

/-- Linear change of variables reducing the operator represented by a
positive definite matrix to the Euclidean Laplacian. -/
theorem exists_pullback (e : OrthonormalBasis d ℝ V) {A : Matrix d d ℝ} (ha : A.PosDef) :
    ∃ T : V ≃L[ℝ] V, ∀ (P : V → ℝ) (y : V), ContDiffAt ℝ 2 P (T y) →
      Laplacian.laplacian (P ∘ T) y = (A * hessian e P (T y)).trace := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  have hu : IsUnit (star R) := isUnit_of_mul_isUnit_left
    (hR ▸ ha.isUnit : IsUnit (star R * R))
  let T := (Matrix.toLinearEquiv e.toBasis (star R)
    ((isUnit_iff_isUnit_det _).mp hu)).toContinuousLinearEquiv
  have hT (i : d) : T (e i) = ∑ j, R i j • e j := by
    change Matrix.toLin e.toBasis e.toBasis (star R) (e.toBasis i) = _
    rw [toLin_self]
    simp
  refine ⟨T,fun P y hP => ?_⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,hR,← trace_mul_cycle R,
    Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (P ∘ T)) y (e i) (e i) = _
  rw [pullback_snd T P y hP,hT i,Matrix.mul_apply]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_eq_conjTranspose,conjTranspose_apply,star_trivial,mul_comm]
  exact congrArg (· * R i k) (hP.isSymmSndFDerivAt (by simp) (e k) (e j))

end MAKH.ViscInterior
