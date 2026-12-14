module

import MAKH

open MAKH.Transport Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example {J D : E →L[ℝ] E} (hj : ∀ X, J (J X) = -X)
    (hd : ∀ X, D (J X) = -J (D X)) (X : E) :
    generator J D (J X) - J (generator J D X) = D X :=
  commutator hj hd X

example [CompleteSpace E] {J D : ℝ → E →L[ℝ] E} {δ η : ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)
    (hδ : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ δ)
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t - D 0‖ ≤ η)
    (hc : ContinuousOn D (Icc 0 1)) (hsmall : δ ≤ 1) :
    ∃ U : ℝ → E →L[ℝ] E, U 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U ((generator (J t) (D t)).comp (U t)) (Icc 0 1) t ∧
        (∀ X, ‖U t X‖ = ‖X‖ ∧ J t (U t X) = U t (J 0 X)) ∧
        ‖U t - ContinuousLinearMap.id ℝ E‖ ≤ δ / 2 ∧
        ‖U t - (ContinuousLinearMap.id ℝ E + t • generator (J 0) (D 0))‖ ≤
          η / 2 + 3 * δ ^ 2 / 4 :=
  exists_unitary_transport hJ hj ho hδ hη hc hsmall
