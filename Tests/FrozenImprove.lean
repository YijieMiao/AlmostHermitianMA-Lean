module

import MAKH

open Matrix Metric Set MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V d ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype d] [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]
variable [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ V) (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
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
    (hmod : ∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * a * ‖y‖^ν)
    (hP : op κ E W (hessian e (Jet.poly 0 c L A) 0) = f₀)
    (hr : ∀ y ∈ ball (0:V) s, |op κ E W (hessian e u y) - f₀| ≤ μ)
    (hb : ∀ y, ‖y‖ = 1 → (u (s • y) - Jet.poly 0 c L A (s • y)) / s^2 = v y)
    (he : ∀ y ∈ ball (0:V) 1,
      op κ E W (hessian e (Jet.poly 0 c L A) 0 + hessian e v y) = f₀) :
    let A' := A + Jet.d2 v 0
    let P' := Jet.poly 0 (c + s^2*v 0) (L + s • fderiv ℝ v 0) A'
    (∀ z w, A' z w = A' w z) ∧
    (∀ x, Jet.d2 P' x - Jet.d2 (Jet.poly 0 c L A) x = Jet.d2 v 0 ∧
      op κ E W (hessian e P' x) = f₀) ∧
    ‖A' - A‖ ≤ D * a ∧
    (∀ x ∈ ball (0:V) (s*τ), |u x - P' x| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2) :=
  improve e E hκ h₁ hη hw u v f₀ c L A hA hs ht ht' ha hν hsmall hc hu hdu hv hdv
    hV hmod hP hr hb he
