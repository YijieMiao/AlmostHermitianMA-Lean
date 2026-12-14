module

public import MAKH.FrameData
public import MAKH.SharpChart

@[expose] public section

/-! Estimates on the affine term of the chart MA operator. The trace
bound here follows from the coordinate derivative bounds. -/

noncomputable section
namespace MAKH.Sharp
open Matrix Set Metric MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal

section Bounds
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : V} {r C : ℝ} {u : V → ℝ} {K H : ℝ≥0}

theorem controlled_affine
    {B : V → Z} {L : V → (V →L[ℝ] ℝ) →L[ℝ] Z}
    (hc : 0 ≤ C) (hb : Controlled B (closedBall p r) C)
    (hl : Controlled L (closedBall p r) C)
    (hu : ∀ z ∈ closedBall p r, ContDiffAt ℝ 3 u z)
    (hk : ∀ z ∈ closedBall p r, ‖fderiv ℝ u z‖ ≤ K)
    (hh : ∀ z ∈ closedBall p r, ‖Jet.d2 u z‖ ≤ H) :
    Controlled (fun z ↦ B z + L z (fderiv ℝ u z)) (closedBall p r)
      (C + C*K + C*H) := by
  have hd (z) (hz : z ∈ closedBall p r) : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  constructor
  · intro z hz
    exact (norm_add_le _ _).trans ((add_le_add (hb.1 z hz)
      (((L z).le_opNorm _).trans (mul_le_mul (hl.1 z hz) (hk z hz) (norm_nonneg _) hc))).trans
        (le_add_of_nonneg_right (by positivity)))
  intro x hx y hy
  have hdg : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ H * dist x y := by
    rw [dist_eq_norm]
    exact (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hd hh hy hx
  have h₁ := ((L x - L y).le_opNorm (fderiv ℝ u x)).trans
    (mul_le_mul (hl.2 x hx y hy) (hk x hx) (norm_nonneg _) (by positivity))
  have h₂ := ((L y).le_opNorm (fderiv ℝ u x - fderiv ℝ u y)).trans
    (mul_le_mul (hl.1 y hy) hdg (norm_nonneg _) hc)
  have he : B x + L x (fderiv ℝ u x) - (B y + L y (fderiv ℝ u y)) =
      (B x - B y) + (L x - L y) (fderiv ℝ u x) + L y (fderiv ℝ u x - fderiv ℝ u y) := by
    rw [map_sub,_root_.sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hb.2 x hx y hy) h₁)) h₂).trans_eq (by ring))

omit [InnerProductSpace ℝ V] [NormedSpace ℝ Z] in
theorem controlled_power {f : V → Z} {α : ℝ≥0} (hc : 0 ≤ C)
    (hf : Controlled f (closedBall p r) C) (hr : 2*r ≤ 1) (hα : α ≤ 1) :
    ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖f x - f y‖ ≤ C * dist x y ^ (α:ℝ) := by
  intro x hx y hy
  have hd : dist x y ≤ 1 := by
    linarith [dist_triangle_right x y p,mem_closedBall.mp hx,mem_closedBall.mp hy]
  refine (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with h|h
  · exact h.ge.trans (Real.rpow_nonneg dist_nonneg _)
  simpa using Real.rpow_le_rpow_of_exponent_ge h hd
    (show (α:ℝ) ≤ 1 by exact_mod_cast hα)
end Bounds

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

theorem trace_from_jet {A : Matrix ι ι ℂ} {P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ}
    {u : Space d → ℝ} {z : Space d} {C H : ℝ}
    (hc : 0 ≤ C) (ha : ‖A‖ ≤ C) (hp : ‖P‖ ≤ C) (hh : ‖Jet.d2 u z‖ ≤ H) :
    (A + P (N u z)).trace.re ≤ Fintype.card ι * (C + C * (coordCost d * H)) := by
  let R := A + P (N u z)
  have he (i : ι) : (R i i).re ≤ ‖R‖ := by
    apply (Complex.re_le_norm _).trans
    let e : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
    have h := (PiLp.norm_apply_le _ i).trans (R.l2_opNorm_mulVec e)
    simpa [e, EuclideanSpace.single, Matrix.mulVec_single] using h
  have ht : R.trace.re ≤ Fintype.card ι * ‖R‖ := by
    simpa [Matrix.trace, Complex.re_sum] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ he i)
  have hn := (N_le u z).trans (mul_le_mul_of_nonneg_left hh (coordCost_nonneg d))
  exact ht.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ha ((P.le_opNorm _).trans (mul_le_mul hp hn (norm_nonneg _) hc))))
      (Nat.cast_nonneg _))

end MAKH.Sharp
