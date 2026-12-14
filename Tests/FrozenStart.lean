module

import MAKH

open Matrix Set Metric MAKH MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ η : ℝ} {d : Type*} [Fintype d] [DecidableEq d]

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V → ℝ) (p : V) (A : V →L[ℝ] V →L[ℝ] ℝ) {s K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hu : ∀ x ∈ ball p s, DifferentiableAt ℝ u x)
    (hg : ∀ x ∈ ball p s, ‖fderiv ℝ u x‖ ≤ K)
    (hA : ‖A‖ ≤ B) (x : V) (hx : x ∈ ball p s) :
    |u x - Jet.poly p (u p) (fderiv ℝ u p) A x| ≤ (2 * K + B / 2) / s * s ^ 2 :=
  initial_error u p A hs hs₁ hu hg hA x hx

-- MA L1819–1829, using only first derivatives of the solution.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
      (∀ x ∈ ball p s, |u x - P x| ≤ (2 * K + B/2) / s * s^2) :=
  initial_polynomial e u p E hκ h₁ hη hw f₀ hs hs₁ hu hg
