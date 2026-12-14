module

public import MAKH.Frozen
public import MAKH.IntrinsicNormalization

@[expose] public section
open Matrix Set MAKH.Intrinsic MAKH.Chart
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] {n : ℕ}

def direction (j : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (X Y : V) : V :=
  (4:ℝ)⁻¹ • (B Y X - B X Y + (B (j Y) (j X) - B (j X) (j Y)))

theorem split_hessian {u : V → ℝ} {J : V → V →L[ℝ] V} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (X Y : V) :
    complexHessian J u x X Y =
      (fderiv ℝ (fderiv ℝ u) x (J x X) Y - fderiv ℝ (fderiv ℝ u) x X (J x Y))/2 +
        fderiv ℝ u x (direction (J x) (fderiv ℝ J x) X Y) := by
  have hd (v w : V) := covariant_dc 0 hu hJ v w
  simp only [realHessian,covJ,_root_.zero_apply,map_zero,sub_zero,add_zero] at hd
  unfold complexHessian type11 ddc direction
  simp only [hd,hj,map_neg,map_smul,map_add,map_sub,smul_eq_mul]
  rw [hu.isSymmSndFDerivAt (by simp) Y (J x X), hu.isSymmSndFDerivAt (by simp) (J x Y) X]
  ring

/-- Columns eₐ − iJeₐ in the real chart basis. -/
def columns (e : OrthonormalBasis d ℝ V) (j : V →L[ℝ] V) (v : Fin n → V) :
    Matrix d (Fin n) ℂ :=
  Matrix.of fun k i => ⟨e.repr (v i) k, -e.repr (j (v i)) k⟩

theorem contract (e : OrthonormalBasis d ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) (X Y : V) :
    (∑ k, ∑ l, e.repr X k * e.repr Y l * B (e k) (e l)) = B X Y := by
  conv => rhs; rw [← e.sum_repr X, ← e.sum_repr Y]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem projection_entry (e : OrthonormalBasis d ℝ V) (j : V →L[ℝ] V) (v : Fin n → V)
    (u : V → ℝ) (x : V) (i k : Fin n) :
    let D := fderiv ℝ (fderiv ℝ u) x
    project (columns e j v) (hessian e u x) i k =
      (⟨(D (v i) (v k) + D (j (v i)) (j (v k)))/2,
        (D (j (v i)) (v k) - D (v i) (j (v k)))/2⟩ : ℂ) := by
  let D := fderiv ℝ (fderiv ℝ u) x
  let W := columns e j v
  change ((1/2:ℝ) • (Wᴴ * ((hessian e u x).map Complex.ofReal) * W)) i k = _
  rw [Matrix.mul_assoc]
  apply Complex.ext
  · simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.smul_re, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      W, columns, hessian, Matrix.of_apply, neg_neg, Finset.mul_sum,
      mul_neg, sub_neg_eq_add]
    rw [← contract e D (v i) (v k), ← contract e D (j (v i)) (j (v k))]
    simp only [D,← Finset.sum_add_distrib]
    conv => rhs; rw [← inv_mul_eq_div, ← one_div]
    simp only [Finset.mul_sum]

    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.smul_im, smul_eq_mul, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      W, columns, hessian, Matrix.of_apply, neg_neg, Finset.mul_sum, mul_neg]
    rw [← contract e D (j (v i)) (v k), ← contract e D (v i) (j (v k))]
    simp only [D, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    conv => rhs; rw [← inv_mul_eq_div, ← one_div]
    simp only [Finset.mul_sum]

    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end MAKH.Frozen
