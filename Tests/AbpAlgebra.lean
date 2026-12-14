module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic Module Matrix
open scoped RealInnerProductSpace MatrixOrder ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

example (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hj : ∀ X, j (j X) = -X) (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    {c : ℝ} (he : realWedge A ha ^ n = c • realWedge B hs ^ n) :
    (formOp j A).det = (formOp j B).det * c ^ 2 :=
  formOp_det hd j hj A B ha ht hp hs htB hpB he

example {S A : E →ₗ[ℝ] E} (hs : S.IsPositive)
    (ha : A.IsSymmetric) (j : E →ₗ[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (hle : ∀ X, (⟪S X,X⟫ + ⟪S (j X),j X⟫) / 2 ≤ ⟪A X,X⟫) : |S.det| ≤ A.det :=
  det_le_of_projected_le hs ha j hj hle

end MAKH.Abp
end
