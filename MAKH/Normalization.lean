module

public import MAKH.Matrix
public import MAKH.Projection
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

/-! Comparison in the pointwise unitary representation. The logarithm G
denotes log(ω_gⁿ/χⁿ). Chart representatives are compositions with
the actual inverses of the charts. In particular the extrema of the local
potentials are deduced, not assumed. -/

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
namespace MAKH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_mono_pos {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hle : A ≤ B) :
    A.det.re ≤ B.det.re := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef (Matrix.le_iff.mp hle)
  have ha := (Complex.pos_iff.mp hA.det_pos).1
  have hb := (Complex.pos_iff.mp hB.det_pos).1
  have h := matrix_log_det_ratio_nonneg hA hle
  rw [Real.log_div hb.ne' ha.ne', sub_nonneg] at h
  exact (Real.log_le_log_iff ha hb).mp h

omit [DecidableEq ι] in
theorem matrix_order_of_quadratic {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : ι → ℂ, (star v ⬝ᵥ A *ᵥ v).re ≤ (star v ⬝ᵥ B *ᵥ v).re) :
    A ≤ B := by
  have hs := hB.sub hA
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hs, fun v => Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
    exact sub_nonneg.mpr (h v)
  · exact (hs.im_star_dotProduct_mulVec_self v).symm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

noncomputable def localPotential (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M]
    (φ : M → ℝ) (x : M) : E → ℝ := φ ∘ (chartAt E x).symm

/-- Section 2.1. The unitary matrix of the positive form is specified only
by its quadratic form, evaluated on all vectors in a frame at each point.
The determinant equation is written with a real logarithmic volume ratio. -/
theorem normalization_bounds [CompactSpace M] [Nonempty M]
    (φ F G : M → ℝ) (b : ℝ) (J : M → E → E →L[ℝ] E)
    (V : M → (ι → ℂ) → E) (A : M → Matrix ι ι ℂ)
    (hφ : Continuous φ)
    (hu : ∀ x, ContDiffAt ℝ 2 (localPotential E φ x) (chartAt E x x))
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hA : ∀ x, (A x).PosDef)
    (hQ : ∀ x v, (star v ⬝ᵥ A x *ᵥ v).re = (star v ⬝ᵥ v).re +
      Chart.complexHessian (J x) (localPotential E φ x) (chartAt E x x)
        (V x v) (J x (chartAt E x x) (V x v)))
    (he : ∀ x, (A x).det.re = Real.exp (F x + b - G x)) :
    ∃ x y, (∀ z, φ x ≤ φ z) ∧ (∀ z, φ z ≤ φ y) ∧
      1 ≤ A x ∧ A y ≤ 1 ∧ G x - F x ≤ b ∧ b ≤ G y - F y := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuousOn
  have hmin : IsLocalMin (localPotential E φ x) (chartAt E x x) := by
    apply Eventually.of_forall
    intro z
    simp only [localPotential, Function.comp_apply, (chartAt E x).left_inv (mem_chart_source E x)]
    exact hx (mem_univ _)
  have hmax : IsLocalMax (localPotential E φ y) (chartAt E y y) := by
    apply Eventually.of_forall
    intro z
    simp only [localPotential, Function.comp_apply, (chartAt E y).left_inv (mem_chart_source E y)]
    exact hy (mem_univ _)
  have hx' : 1 ≤ A x := by
    apply matrix_order_of_quadratic isHermitian_one (hA x).isHermitian
    intro v
    rw [hQ, one_mulVec]
    exact le_add_of_nonneg_right (Chart.complexHessian_nonneg (hJJ x) (hu x) (hJ x) hmin _)
  have hy' : A y ≤ 1 := by
    apply matrix_order_of_quadratic (hA y).isHermitian isHermitian_one
    intro v
    rw [hQ, one_mulVec]
    exact add_le_of_nonpos_right (Chart.complexHessian_nonpos (hJJ y) (hu y) (hJ y) hmax _)
  have hxv := det_mono_pos Matrix.PosDef.one hx'
  have hyv := det_mono_pos (hA y) hy'
  rw [he, det_one, Complex.one_re, Real.one_le_exp_iff] at hxv
  rw [he, det_one, Complex.one_re, Real.exp_le_one_iff] at hyv
  exact ⟨x, y, fun z => hx (mem_univ z), fun z => hy (mem_univ z), hx', hy',
    by linarith only [hxv], by linarith only [hyv]⟩

/-- The modulus survives addition of the constant and the background term.
The bound is independent of any derivative of F. -/
theorem log_density_modulus {X : Type*} [PseudoMetricSpace X]
    {F G : X → ℝ} {A : X → Matrix ι ι ℂ} {b R C : ℝ} {Ω : ℝ → ℝ}
    (he : ∀ x, (A x).det.re = Real.exp (F x + b - G x))
    (hf : ∀ x y, dist x y ≤ R → |F x - F y| ≤ Ω (dist x y))
    (hg : ∀ x y, dist x y ≤ R → |G x - G y| ≤ C * dist x y) (x y : X) (hd : dist x y ≤ R) :
    |Real.log (A x).det.re - Real.log (A y).det.re| ≤ Ω (dist x y) + C * dist x y := by
  rw [he, he, Real.log_exp, Real.log_exp,
    show F x + b - G x - (F y + b - G y) = (F x - F y) - (G x - G y) by ring]
  exact (abs_sub _ _).trans (add_le_add (hf x y hd) (hg x y hd))

end MAKH
