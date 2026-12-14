module

import MAKH

noncomputable section

open MAKH MAKH.TwoPoint
open Module
open scoped RealInnerProductSpace
open MAKH.Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

example [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2*n)
    (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)
    (i : Fin n) (e : E) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, b (.inl i) = e ∧
      ∀ j, b (.inr j) = J (b (.inl j)) :=
  MAKH.TwoPoint.adapted_at hd J hJJ horth i e he

variable {J : E →L[ℝ] E} {K : F →L[ℝ] F}
  {δ A : ℝ} {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E}
  {U T : E ≃ₗᵢ[ℝ] F}

example (hKK : ∀ y, K (K y) = -y) (ho : ∀ y, ‖K y‖ = ‖y‖)
    (hb : ∀ j, b (.inr j) = J (b (.inl j))) (i : Fin n)
    (hd : 0 ≤ δ) (hδ : ∀ x, ‖x‖ ≤ 1 → ‖U.symm (K (U x)) - J x‖ ≤ δ) :
    ∃ T : E ≃ₗᵢ[ℝ] F, T (b (.inl i)) = U (b (.inl i)) ∧
      (∀ j, T (b (.inr j)) = K (T (b (.inl j)))) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖T x - U x‖ ≤ 13^(n+1)*δ :=
  MAKH.TwoPoint.match_basis hKK ho hb i hd hδ
