module

import MAKH

open Set ContinuousLinearMap MAKH MAKH.Transport

set_option maxHeartbeats 480000

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {J : E → E →L[ℝ] E}
  {P Q : ℝ → E →L[ℝ] E} {γ v : ℝ → E} {t : ℝ}

example (hγ : HasDerivAt γ (v t) t) (hJ : DifferentiableAt ℝ J (γ t))
    (hp : HasDerivAt P ((P t).comp (Γ (γ t) (v t))) t)
    (hq : HasDerivAt Q (-((Γ (γ t) (v t)).comp (Q t))) t) :
    HasDerivAt (fun s ↦ ((P s).comp (J (γ s))).comp (Q s))
      (((P t).comp (Chart.covJMap (Γ (γ t)) J (γ t) (v t))).comp (Q t)) t :=
  parallel_derivative hγ hJ hp hq

example (hγ : HasDerivAt γ (v t) t)
    (hv : HasDerivAt v (-(Γ (γ t) (v t) (v t))) t)
    (hd : DifferentiableAt ℝ (covariantJ Γ J) (γ t))
    (hp : HasDerivAt P ((P t).comp (Γ (γ t) (v t))) t)
    (hq : HasDerivAt Q (-((Γ (γ t) (v t)).comp (Q t))) t) :
    HasDerivAt (parallelD Γ J P Q γ v)
      (((P t).comp (secondJ Γ J (γ t) (v t))).comp (Q t)) t :=
  parallel_second_derivative hγ hv hd hp hq

example [FiniteDimensional ℝ E] {M r : ℝ} {F G : ℝ × U → E}
    (hg : Moving.GeodesicFamily Γ F G) (hp : Moving.InverseFrame Γ F G P)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Q (-((Γ (F (t,0)) (G (t,0))).comp (Q t))) t)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, Q t (P t X) = X)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J (F (t,0)) (J (F (t,0)) X) = -X)
    (horth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖P t (J (F (t,0)) X)‖ = ‖P t X‖)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ J (F (t,0)))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (covariantJ Γ J) (F (t,0)))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
       ‖Γ (F (t,0))‖ ≤ M ∧ ‖covariantJ Γ J (F (t,0))‖ ≤ M ∧
       (∀ Y, ‖fderiv ℝ (covariantJ Γ J) (F (t,0)) Y‖ ≤ M * ‖Y‖) ∧
       ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M ∧ ‖G (t,0)‖ ≤ r)
    (hsmall : M ^ 3 * r ≤ 1) :
    ∃ W : E ≃ₗᵢ[ℝ] E, (∀ X, J (F (1,0)) (Q 1 (W X)) = Q 1 (W (J (F (0,0)) X))) ∧
      ‖W.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
        M ^ 3 * r / 2 ∧
      ‖W.toContinuousLinearEquiv.toContinuousLinearMap -
        (ContinuousLinearMap.id ℝ E +
          (-1/2 : ℝ) • (covariantJ Γ J (F (0,0)) (G (0,0))).comp (J (F (0,0))))‖ ≤
        (M ^ 2 * (3 * M ^ 2 + M) / 2 + 3 * (M ^ 3) ^ 2 / 4) * r ^ 2 :=
  corrected_parallel_endpoint hg hp hq hinv hj horth hJ hK hbound hsmall
