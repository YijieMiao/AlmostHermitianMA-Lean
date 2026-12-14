module

public import MAKH.Frozen
public import MAKH.Jet
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [DecidableEq ι]
variable {κ η : ℝ}

/-- The initial approximation requires only a bound for the first derivatives.
The radius factor is explicit and no second derivative of u is taken. -/
theorem initial_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V → ℝ) (p : V) (A : V →L[ℝ] V →L[ℝ] ℝ) {s K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hu : ∀ x ∈ ball p s, DifferentiableAt ℝ u x)
    (hg : ∀ x ∈ ball p s, ‖fderiv ℝ u x‖ ≤ K)
    (hA : ‖A‖ ≤ B) (x : V) (hx : x ∈ ball p s) :
    |u x - Jet.poly p (u p) (fderiv ℝ u p) A x| ≤ (2 * K + B / 2) / s * s ^ 2 := by
  have hK := (norm_nonneg _).trans (hg p (mem_ball_self hs))
  have hB := (norm_nonneg A).trans hA
  have hx' : ‖x-p‖ ≤ s := by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le
  have h₀ := (convex_ball p s).norm_image_sub_le_of_norm_fderiv_le hu hg (mem_ball_self hs) hx
  have h₁ := ((fderiv ℝ u p).le_opNorm (x-p)).trans
    (mul_le_mul (hg p (mem_ball_self hs)) hx' (norm_nonneg _) hK)
  have h₂ := ((A (x-p)).le_opNorm (x-p)).trans
    (mul_le_mul ((A.le_opNorm _).trans (mul_le_mul hA hx' (norm_nonneg _) hB))
      (hx'.trans hs₁) (norm_nonneg _) (mul_nonneg hB hs.le))
  rw [Real.norm_eq_abs] at h₀ h₁ h₂
  rw [Jet.poly, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), pow_two, ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  linarith only [h₀.trans (mul_le_mul_of_nonneg_left hx' hK),h₁,h₂]

private theorem scaled_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : ℝ) (y : Y) (hy : ‖y‖ ≤ 1) : ‖t • y‖ ≤ |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hy

/-- MA L1819–1829, including the scalar choice, its uniform bound, the
Hessian identity in any orthonormal basis and the starting error a₀s². -/
theorem initial_polynomial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nonempty d] (e : OrthonormalBasis d ℝ V) (u : V → ℝ) (p : V)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η) (hw : (gram W).map Complex.ofReal ∈ window d η)
    (f₀ : ℝ) {s K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hu : ∀ x ∈ ball p s, DifferentiableAt ℝ u x)
    (hg : ∀ x ∈ ball p s, ‖fderiv ℝ u x‖ ≤ K) :
    let B := (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) / (Fintype.card d * (κ * (η/2)))
    ∃ t : ℝ, |t| ≤ B ∧
      let A : V →L[ℝ] V →L[ℝ] ℝ := t • innerSL ℝ
      let P := Jet.poly p (u p) (fderiv ℝ u p) A
      ‖A‖ ≤ B ∧
      (∀ x, hessian e P x = t • 1 ∧ op κ E W (hessian e P x) = f₀) ∧
      (∀ x ∈ ball p s, |u x - P x| ≤ (2 * K + B/2) / s * s^2) := by
  intro B
  obtain ⟨t,ht,hb⟩ := initial_scalar hκ h₁ hη E hw f₀
  have htB : |t| ≤ B :=
    hb.trans (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl
      (op_zero_bound hκ h₁ E W))) (by positivity))
  refine ⟨t,htB,?_⟩
  intro A P
  have hAn : ‖A‖ ≤ B :=
    (scaled_norm (Y := V →L[ℝ] V →L[ℝ] ℝ) t (innerSL ℝ) (norm_innerSL_le ℝ)).trans htB
  have hsymm (v w) : A v w = A w v := by
    change t * ⟪v,w⟫ = t * ⟪w,v⟫
    rw [real_inner_comm]
  refine ⟨hAn,?_,initial_error u p A hs hs₁ hu hg hAn⟩
  intro x
  have hx : hessian e P x = t • 1 := by
    unfold hessian P
    rw [Jet.poly_hessian _ _ _ _ hsymm]
    ext i j
    change t * ⟪e i,e j⟫ = t * ((1 : Matrix d d ℝ) i j)
    rw [orthonormal_iff_ite.mp e.orthonormal,Matrix.one_apply]
  exact ⟨hx,by rw [hx,ht]⟩

end MAKH.Frozen
