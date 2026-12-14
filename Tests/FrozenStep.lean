module

import MAKH

open Set Metric MAKH MAKH.Frozen
variable {V d : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example (D : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/4 ∧ D * τ^ν ≤ 1/2 :=
  choose_ratio D hν

example (p : V) (c b : ℝ) (L M : V →L[ℝ] ℝ)
    (A B : V →L[ℝ] V →L[ℝ] ℝ) {s : ℝ} (hs : 0 < s) (x : V) :
    Jet.poly p (c + s^2*b) (L + s • M) (A+B) x =
      Jet.poly p c L A x + s^2 * Jet.poly 0 b M B (s⁻¹ • (x-p)) :=
  update_formula p c b L M A B hs x

example (u P Q : V → ℝ) (p : V) {s τ a C μ : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (h : ∀ y ∈ ball (0:V) τ, |(u (p + s • y) - P (p + s • y)) / s^2 - Q y| ≤
      C * μ + (a/2) * τ^2) (x : V) (hx : x ∈ ball p (s*τ)) :
    |u x - (P x + s^2 * Q (s⁻¹ • (x-p)))| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2 :=
  updated_error u P Q p hs ht h x hx

-- MA L1862–1880, with P and P' actual polynomials and v the comparison function.
example (e : d → V) (F : Matrix d d ℝ → ℝ) (f₀ : ℝ)
    (u v : V → ℝ) (p : V) (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ z w, A z w = A w z)
    {s τ a C μ D ν : ℝ} (hs : 0 < s) (ht : 0 < τ) (ha : 0 ≤ a) (hν : 0 < ν)
    (hsmall : D * τ^ν ≤ 1/2)
    (hv : ∀ y ∈ ball (0:V) τ, ContDiffAt ℝ 2 v y)
    (hb : ‖Jet.d2 v 0‖ ≤ D * a)
    (hmod : ∀ y ∈ ball (0:V) τ, ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * a * ‖y‖^ν) :
    let P := Jet.poly p c L A
    let w := fun y => (u (p + s • y) - P (p + s • y)) / s^2
    (∀ y ∈ ball (0:V) τ, |w y - v y| ≤ C * μ) →
    F (hessian e P p + hessian e v 0) - f₀ = 0 →
    let A' := A + Jet.d2 v 0
    let P' := Jet.poly p (c + s^2*v 0) (L + s • fderiv ℝ v 0) A'
    (∀ z w, A' z w = A' w z) ∧
    (∀ x, Jet.d2 P' x - Jet.d2 P x = Jet.d2 v 0 ∧ F (hessian e P' x) = f₀) ∧
    ‖A' - A‖ ≤ D * a ∧
    (∀ x ∈ ball p (s*τ), |u x - P' x| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2) :=
  quadratic_step e F f₀ u v p c L A hA hs ht ha hν hsmall hv hb hmod
