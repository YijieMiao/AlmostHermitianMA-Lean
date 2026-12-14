module

import MAKH

noncomputable section
open MAKH.Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {J : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}

set_option maxHeartbeats 1300000

example (hd : Module.finrank ℝ E = 2*n)
    (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    (hs : ∀ x y, A x y = A y x) (hA : ∀ x y, A (J x) (J y) = A x y)
    (hp : ∀ x, x ≠ 0 → 0 < A x x) :
    (∀ μ : ℝ, Even (Module.finrank ℝ (Module.End.eigenspace (raised A) μ))) ∧
    ∃ (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (l : Fin n → ℝ),
      (∀ i, b (.inr i) = J (b (.inl i))) ∧
      (∀ i, 0 < l i) ∧ (∀ i, l i = A (b (.inl i)) (b (.inl i))) ∧
      (∀ j, raised A (b j) = Sum.elim l l j • b j) ∧
      (raised A).charpoly = (∏ i, (Polynomial.X - Polynomial.C (l i)))^2 ∧
      LinearMap.trace ℝ E (raised A) = 2*(∑ i, l i) ∧
      complexTrace J (A.comp J) = ∑ i, l i ∧
      (raised A).det = (∏ i, l i)^2 ∧
      (formMatrix J (A.comp J) b).det = ((∏ i, l i : ℝ) : ℂ) ∧
      realWedge (A.comp J) (associated_skew hJJ hs hA) ^ n =
        (∏ i, l i) • realWedge (fundamental J) (fundamental_skew J hJJ horth) ^ n :=
  paired_spectrum hd hJJ horth hs hA hp
