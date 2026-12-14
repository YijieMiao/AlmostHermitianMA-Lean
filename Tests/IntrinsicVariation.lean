module

import MAKH

open MAKH.Transport Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example [FiniteDimensional ℝ E] {J D DD : ℝ → E →L[ℝ] E} {M K r : ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (DD t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ M * r)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖DD t‖ ≤ K * r ^ 2)
    (hsmall : M * r ≤ 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, (∀ X, J 1 (U X) = U (J 0 X)) ∧
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ M * r / 2 ∧
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap -
        (ContinuousLinearMap.id ℝ E + generator (J 0) (D 0))‖ ≤
        (K / 2 + 3 * M ^ 2 / 4) * r ^ 2 :=
  unitary_endpoint hJ hj ho hD hb hc hsmall

example [CompleteSpace E] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (j : E →L[ℝ] E) (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) (p : ℝ)
    {h : Z → E} (hi : Integrable h μ) (hm : ∫ z, h z ∂μ = 0) (X : E) :
    (∫ z, V j ξ p (h z) ∂μ) = 0 ∧ (∫ z, H j d ξ p (h z) X ∂μ) = 0 :=
  variations_mean j d ξ p hi hm X

example {j k : E →L[ℝ] E} (hj : ∀ X, j (j X) = -X) (ξ : E →L[ℝ] ℝ)
    (p : ℝ) (h : E) (U : E →L[ℝ] E) (hU : ∀ X, k (U X) = U (j X)) (X : E) :
    k (T j ξ p h U X) = T j ξ p h U (j X) :=
  T_complex hj ξ p h U hU X

example (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, B X Y = B Y X) (Y Z : E) :
    |B Y Y - B Z Z| ≤ ‖B‖ * ‖Y - Z‖ * ‖Y + Z‖ :=
  hessian_replacement B hs Y Z

example [FiniteDimensional ℝ E] {J D DD A : ℝ → E →L[ℝ] E} {M K C r : ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (DD t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ M * r)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖DD t‖ ≤ K * r ^ 2)
    (hsmall : M * r ≤ 1) (hA : ContinuousOn A (Icc 0 1))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ C * r ^ 2) (hcurv : C * r ^ 2 ≤ 1/2)
    (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p)
    (h : E) (hinit : D 0 = d h) :
    ∃ U : E →L[ℝ] E, (∀ X, ‖U X‖ = ‖X‖) ∧
      (∀ X, J 1 (T (J 0) ξ p h U X) = T (J 0) ξ p h U (J 0 X)) ∧
      ∀ (X : E) (Y Y' : ℝ → E), MAKH.Moving.IsJacobi A Y Y' → Y 0 = X →
        Y' 0 = H (J 0) d ξ p h X →
        ‖Y 1 - T (J 0) ξ p h U X‖ ≤ 2 * C * r ^ 2 * (‖X‖ + ‖H (J 0) d ξ p h X‖) +
          ((K / 2 + 3 * M ^ 2 / 4) * r ^ 2 * ‖X‖ +
           M * r / 2 * ((|ξ X| + |ξ (J 0 X)|) * ‖h‖)) :=
  paired_velocity hJ hj ho hD hb hc hsmall hA hC hcurv d ξ hp h hinit
