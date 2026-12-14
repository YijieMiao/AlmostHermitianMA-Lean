module

public import MAKH.FrozenCompare

@[expose] public section

open Matrix Metric Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace MAKH.Frozen

variable {V d ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype d] [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]
variable [Fintype ι] [DecidableEq ι]

/-- Combine the spatial rescaling, the actual shifted MA operator, interior
comparison and the polynomial update at the chart origin. This is an implication
for any given pair u,v. It does not supply a Dirichlet solution, nor does it show
that the bounds for the Hessian of v hold with uniform D and ν. -/
theorem improve (e : OrthonormalBasis d ℝ V) (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    {κ η : ℝ} (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u v : V → ℝ) (f₀ c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ z w, A z w = A w z)
    {s τ a C μ D ν : ℝ} (hs : 0 < s) (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (ha : 0 ≤ a) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hc : 1 ≤ 2 * Fintype.card d * (κ * (η/2)) * C)
    (hu : ContinuousOn u (closedBall 0 s)) (hdu : ∀ y ∈ ball (0:V) s, ContDiffAt ℝ 2 u y)
    (hv : ContinuousOn v (closedBall 0 1)) (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hV : ‖Jet.d2 v 0‖ ≤ D * a)
    (hmod : ∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * a * ‖y‖^ν) :
    let P := Jet.poly (0:V) c L A
    let F := op κ E W
    F (hessian e P 0) = f₀ →
    (∀ y ∈ ball (0:V) s, |F (hessian e u y) - f₀| ≤ μ) →
    (∀ y, ‖y‖ = 1 → (u (s • y) - P (s • y)) / s^2 = v y) →
    (∀ y ∈ ball (0:V) 1, F (hessian e P 0 + hessian e v y) = f₀) →
    let A' := A + Jet.d2 v 0
    let P' := Jet.poly 0 (c + s^2*v 0) (L + s • fderiv ℝ v 0) A'
    (∀ z w, A' z w = A' w z) ∧
    (∀ x, Jet.d2 P' x - Jet.d2 P x = Jet.d2 v 0 ∧ F (hessian e P' x) = f₀) ∧
    ‖A' - A‖ ≤ D * a ∧
    (∀ x ∈ ball (0:V) (s*τ), |u x - P' x| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2) := by
  intro P F hP hres hb he
  let G := fun N => F (hessian e P 0 + N) - F (hessian e P 0)
  let w := fun y => (u (s • y) - P (s • y)) / s^2
  have hG (Q N : Matrix d d ℝ) (hn : N.PosSemidef) :
      κ * (η/2) * N.trace ≤ G (Q + N) - G Q := by
    unfold G
    rw [sub_sub_sub_cancel_right,← add_assoc]
    exact (op_elliptic hκ h₁ E hw _ hn).1
  have hp : ContDiff ℝ 2 P := by unfold P Jet.poly; fun_prop
  have hball (y) (hy : y ∈ ball (0:V) 1) : s • y ∈ ball (0:V) s := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (by simpa using hy)
  have hclosed : MapsTo (fun y => s • y) (closedBall (0:V) 1) (closedBall 0 s) := by
    intro y hy
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (by simpa using hy)
  have hw' : ContinuousOn w (closedBall (0:V) 1) :=
    ((hu.sub hp.continuous.continuousOn).comp
      (continuous_const.smul continuous_id).continuousOn hclosed).div_const _
  have hdw (y) (hy : y ∈ ball (0:V) 1) : ContDiffAt ℝ 2 w y :=
    (((hdu _ (hball y hy)).sub hp.contDiffAt).comp y
      (show ContDiffAt ℝ 2 (fun z : V => s • z) y by fun_prop)).div_const _
  have hr (y) (hy : y ∈ ball (0:V) 1) : |G (hessian e w y)| ≤ μ := by
    have hh : hessian e P (s • y) = hessian e P 0 := by
      unfold hessian P
      rw [Jet.poly_hessian _ _ _ _ hA,Jet.poly_hessian _ _ _ _ hA]
    have hr' := scaled_residual e F hs u P y (hdu _ (hball y hy)) hp.contDiffAt _ hh
    exact (congrArg abs hr').le.trans (by rw [hP]; exact hres _ (hball y hy))
  have he' (y) (hy : y ∈ ball (0:V) 1) : G (hessian e v y) = 0 := by
    exact sub_eq_zero.mpr ((he y hy).trans hP.symm)
  have hsub : ball (0:V) τ ⊆ ball 0 1 := ball_subset_ball (by linarith only [ht'])
  refine quadratic_step e F f₀ u v 0 c L A hA hs ht ha hν hsmall
    (fun y hy => hdv y (hsub hy)) hV (fun y hy => hmod y (ball_subset_ball ht' hy)) ?_
    (sub_eq_zero.mpr (he 0 (mem_ball_self one_pos)))
  intro y hy
  simp only [zero_add]
  exact (compare_solution e G w v (by positivity) hc hG hw' hv hdw hdv hb hr he'
    y (ball_subset_closedBall (hsub hy))).2

end MAKH.Frozen
