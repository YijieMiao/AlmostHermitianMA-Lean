module

public import MAKH.WedgePower
public import MAKH.Matrix
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Arbitrary Hermitian matrices as real exterior forms

The two-form is defined by multiplying linear forms in the exterior algebra
of the real dual. Its evaluation, complex invariance and positivity follow
from the Hermitian pairing. The determinant identity follows from a change
of coframe and the expansion of the diagonal form. Finally we prove the
equivalence of the two top-form and scalar Monge–Ampère equations.
-/

namespace MAKH

open ExteriorAlgebra Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Complex covectors obtained by pairing two families of real covectors. -/
noncomputable def complexFrame (x y : Fin n → Module.Dual ℝ E) (i : Fin n) : E →ₗ[ℝ] ℂ where
  toFun u := (x i u : ℂ) + (y i u : ℂ) * Complex.I
  map_add' u v := by simp only [map_add, Complex.ofReal_add]; ring
  map_smul' c u := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring

theorem complexFrame_apply (x y : Fin n → Module.Dual ℝ E) (i : Fin n) (u : E) :
    complexFrame x y i u = (x i u : ℂ) + (y i u : ℂ) * Complex.I := rfl

private noncomputable def reCov : (E →ₗ[ℝ] ℂ) →ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.llcomp ℝ E ℂ ℝ Complex.reLm

private noncomputable def imCov : (E →ₗ[ℝ] ℂ) →ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.llcomp ℝ E ℂ ℝ Complex.imLm

private noncomputable def wedgePair :
    (E →ₗ[ℝ] ℂ) →ₗ[ℝ] (E →ₗ[ℝ] ℂ) →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  LinearMap.mk₂ ℝ (fun z w ↦ ι ℝ (reCov z) * ι ℝ (imCov w) - ι ℝ (imCov z) * ι ℝ (reCov w))
    (by intros; simp only [map_add, add_mul]; abel)
    (by intros; simp only [map_smul, smul_mul_assoc, smul_sub])
    (by intros; simp only [map_add, mul_add]; abel)
    (by intros; simp only [map_smul, mul_smul_comm, smul_sub])

private theorem wedgePair_adjoint (c : ℂ) (z w : E →ₗ[ℝ] ℂ) :
    wedgePair (c • z) w = wedgePair z (star c • w) := by
  have hre (a : ℂ) (v : E →ₗ[ℝ] ℂ) :
      reCov (a • v) = a.re • reCov v - a.im • imCov v := by
    ext u
    exact Complex.mul_re a (v u)
  have him (a : ℂ) (v : E →ₗ[ℝ] ℂ) :
      imCov (a • v) = a.re • imCov v + a.im • reCov v := by
    ext u
    exact Complex.mul_im a (v u)
  simp only [wedgePair, LinearMap.mk₂_apply, hre, him, Complex.star_def, Complex.conj_re,
    Complex.conj_im, map_add, map_sub, map_smul, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm]
  module

private noncomputable def actFrame (A : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → E →ₗ[ℝ] ℂ) (i : Fin n) : E →ₗ[ℝ] ℂ :=
  ∑ j, A i j • z j

private theorem actFrame_apply (A : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → E →ₗ[ℝ] ℂ) (i : Fin n) (u : E) :
    actFrame A z i u = (A *ᵥ (fun j ↦ z j u)) i := by
  simp only [actFrame, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private theorem actFrame_mul (A B : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    actFrame (A * B) z = actFrame A (actFrame B z) := by
  ext i u
  simp only [actFrame_apply, Matrix.mulVec_mulVec]

/-- The real exterior two-form associated with the Hermitian tensor A in the
complex coframe z. This formula is polynomial in the entries of A. -/
noncomputable def hermitianForm (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  ∑ i,
    let w := ∑ j, A i j • z j
    ι ℝ (Complex.reLm.comp (z i)) * ι ℝ (Complex.imLm.comp w) -
    ι ℝ (Complex.imLm.comp (z i)) * ι ℝ (Complex.reLm.comp w)

private theorem hermitianForm_eq (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm A z = ∑ i, wedgePair (z i) (actFrame A z i) := rfl

private theorem wedgePair_eval (z w : E →ₗ[ℝ] ℂ) (u v : E) :
    wedgeEval ![u, v] (wedgePair z w) =
      (star (z u) * w v).im - (star (z v) * w u).im := by
  have hr (f : E →ₗ[ℝ] ℂ) (x : E) : reCov f x = (f x).re := rfl
  have hi (f : E →ₗ[ℝ] ℂ) (x : E) : imCov f x = (f x).im := rfl
  simp only [wedgePair, LinearMap.mk₂_apply, map_sub, wedgeEval_two, hr, hi,
    Complex.star_def, Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

/-- Evaluating the real two-form recovers twice the imaginary part of the
Hermitian pairing, using the convention i dz ∧ d z̄ = 2 dx ∧ dy. -/
theorem hermitianForm_eval {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) (u v : E) :
    wedgeEval ![u, v] (hermitianForm A z) =
      2 * (star (fun i ↦ z i u) ⬝ᵥ A *ᵥ (fun i ↦ z i v)).im := by
  simp only [hermitianForm_eq, map_sum, wedgePair_eval, actFrame_apply,
    Finset.sum_sub_distrib, ← Complex.im_sum]
  change (star (fun i ↦ z i u) ⬝ᵥ A *ᵥ (fun i ↦ z i v)).im -
    (star (fun i ↦ z i v) ⬝ᵥ A *ᵥ (fun i ↦ z i u)).im = _
  rw [← hA.star_dotProduct_mulVec_comm (fun i ↦ z i u) (fun i ↦ z i v),
    Complex.star_def, Complex.conj_im, sub_neg_eq_add, two_mul]

private theorem hermitianForm_congruence (A T : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm (star T * A * T) z = hermitianForm A (actFrame T z) := by
  let w := actFrame A (actFrame T z)
  rw [mul_assoc, hermitianForm_eq, actFrame_mul, actFrame_mul, hermitianForm_eq]
  change (∑ i, wedgePair (z i) (actFrame (star T) w i)) =
    ∑ i, wedgePair (actFrame T z i) (w i)
  simp only [actFrame, map_sum, LinearMap.sum_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, wedgePair_adjoint]
  rw [Finset.sum_comm]

private theorem hermitianForm_diagonal (a : Fin n → ℝ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm (Matrix.diagonal fun i ↦ (a i : ℂ)) z =
      frameForm (fun i ↦ reCov (z i)) (fun i ↦ imCov (z i)) a := by
  rw [hermitianForm_eq, frameForm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : actFrame (diagonal (fun i ↦ (a i : ℂ))) z i = (a i) • z i := by
    apply LinearMap.ext
    intro u
    rw [actFrame_apply, Matrix.mulVec_diagonal, LinearMap.smul_apply, Complex.real_smul]
  rw [he, map_smul, wedgePair, LinearMap.mk₂_apply,
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap (imCov (z i)) (reCov (z i))),
    sub_neg_eq_add, ← two_smul ℝ, smul_smul, mul_comm]

private theorem hermitianForm_one (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm 1 z =
      frameForm (fun i ↦ reCov (z i)) (fun i ↦ imCov (z i)) (fun _ ↦ 1) := by
  simpa only [Complex.ofReal_one, Matrix.diagonal_one] using
    hermitianForm_diagonal (fun _ : Fin n ↦ 1) z

/-- The unit matrix gives the same form as the real coframe definition. -/
theorem hermitianForm_unit (x y : Fin n → Module.Dual ℝ E) :
    hermitianForm 1 (complexFrame x y) = frameForm x y (fun _ ↦ 1) := by
  have hx : (fun i ↦ reCov (complexFrame x y i)) = x := by
    ext i u
    change (complexFrame x y i u).re = x i u
    simp [complexFrame_apply]
  have hy : (fun i ↦ imCov (complexFrame x y i)) = y := by
    ext i u
    change (complexFrame x y i u).im = y i u
    simp [complexFrame_apply]
  rw [hermitianForm_one, hx, hy]

/-- In arbitrary complex covectors, the n-th exterior power acquires exactly
the determinant. The proof conjugates the form itself to a real diagonal
matrix and expands the n-th power there. It does not assume any orientation
or determinant law for the form as input. -/
theorem hermitianForm_top {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) :
    (hermitianForm A z) ^ n = A.det.re • (hermitianForm 1 z) ^ n := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hu : U * star U = 1 := hA.eigenvectorUnitary.property.2
  have he : A = U * diagonal (fun i ↦ (d i : ℂ)) * star U := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have h1 := hermitianForm_congruence 1 (star U) z
  rw [star_star, mul_one, hu, hermitianForm_one (actFrame (star U) z)] at h1
  have h2 := hermitianForm_congruence (diagonal (fun i ↦ (d i : ℂ))) (star U) z
  rw [star_star, ← he, hermitianForm_diagonal d] at h2
  have hd : A.det.re = ∏ i, d i := by
    rw [hA.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [h2, frameForm_pow, hd, h1]

theorem hermitianForm_pow {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (x y : Fin n → Module.Dual ℝ E) :
    (hermitianForm A (complexFrame x y)) ^ n =
      A.det.re • (frameForm x y (fun _ ↦ 1)) ^ n := by
  rw [hermitianForm_top hA, hermitianForm_unit]

/-- Equality of top forms is equivalent to the scalar determinant equation
in the standard coordinates. The nonzero reference form was proved by
explicit evaluation on the real coordinate frame. -/
theorem hermitianForm_torus_iff {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (hermitianForm A (complexFrame torusDx torusDy)) ^ n =
      c • (torusForm (fun _ : Fin n ↦ 1)) ^ n ↔ A.det.re = c := by
  rw [hermitianForm_pow hA]
  change A.det.re • (torusForm (fun _ : Fin n ↦ 1)) ^ n = _ ↔ _
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left (torusForm_unit_pow_ne_zero _),
    sub_eq_zero]

/-- The real form is J-invariant when z is a complex coframe for J. -/
theorem hermitianForm_invariant {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) {J : E → E} (hJ : ∀ i u, z i (J u) = Complex.I * z i u)
    (u v : E) :
    wedgeEval ![J u, J v] (hermitianForm A z) = wedgeEval ![u, v] (hermitianForm A z) := by
  have hr (x : E) : (fun i ↦ z i (J x)) = Complex.I • (fun i ↦ z i x) := funext fun i ↦ hJ i x
  have hi : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, ← sq, Complex.I_sq, neg_neg]
  rw [hermitianForm_eval hA, hermitianForm_eval hA, hr u, hr v, star_smul,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, hi, one_smul]

/-- The real form is strictly positive on (X,JX) whenever the coordinates
of X do not all vanish and A is positive definite. -/
theorem hermitianForm_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (z : Fin n → E →ₗ[ℝ] ℂ) {J : E → E} (hJ : ∀ i u, z i (J u) = Complex.I * z i u)
    {u : E} (hu : (fun i ↦ z i u) ≠ 0) :
    0 < wedgeEval ![u, J u] (hermitianForm A z) := by
  have hr : (fun i ↦ z i (J u)) = Complex.I • (fun i ↦ z i u) := funext fun i ↦ hJ i u
  rw [hermitianForm_eval hA.isHermitian, hr, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, Complex.I_mul_im]
  exact mul_pos (by norm_num) (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hu)).1

/-- Nonvanishing for every coframe, by restricting to a linear section of
the coordinate map. No orientation or volume comparison is assumed. -/
theorem frameForm_unit_pow_ne_zero {x y : Fin n → Module.Dual ℝ E}
    (hs : Function.Surjective (fun u ↦ fun i ↦ (x i u, y i u))) :
    (frameForm x y (fun _ ↦ 1)) ^ n ≠ 0 := by
  let f : E →ₗ[ℝ] (Fin n → ℝ × ℝ) := LinearMap.pi (fun i ↦ (x i).prod (y i))
  have hf : Function.Surjective f := hs
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hx (i : Fin n) : g.dualMap (x i) = torusDx i := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun h : (Fin n → ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ × ℝ) ↦ (h v i).1) hg
  have hy (i : Fin n) : g.dualMap (y i) = torusDy i := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun h : (Fin n → ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ × ℝ) ↦ (h v i).2) hg
  intro hz
  apply torusForm_unit_pow_ne_zero n
  have h := congrArg (ExteriorAlgebra.map g.dualMap) hz
  simp only [frameForm, map_pow, map_sum, map_smul, map_mul, map_apply_ι, hx, hy, map_zero] at h
  exact h

/-- The Monge–Ampère top-form equation is equivalent to the complex
determinant equation for two positive Hermitian tensors in any coframe. -/
theorem hermitianForm_equation {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {x y : Fin n → Module.Dual ℝ E}
    (hs : Function.Surjective (fun u ↦ fun i ↦ (x i u, y i u))) (c : ℝ) :
    (hermitianForm A (complexFrame x y)) ^ n =
      c • (hermitianForm B (complexFrame x y)) ^ n ↔ A.det = (c : ℂ) * B.det := by
  rw [hermitianForm_pow hA.isHermitian, hermitianForm_pow hB.isHermitian, smul_smul,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left (frameForm_unit_pow_ne_zero hs),
    sub_eq_zero]
  rw [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    ← (Complex.pos_iff.mp hA.det_pos).2, ← (Complex.pos_iff.mp hB.det_pos).2]
  simp

end MAKH
