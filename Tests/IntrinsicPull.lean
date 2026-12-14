module

import MAKH

open MAKH MAKH.Intrinsic Module

example {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {k : ℕ} (T : E →ₗ[ℝ] F) (w : ExteriorAlgebra ℝ (Dual ℝ F)) (hw : w ∈ ⋀[ℝ]^k (Dual ℝ F))
    (v : Fin k → E) :
    wedgeEval v (ExteriorAlgebra.map T.dualMap w) = wedgeEval (fun i ↦ T (v i)) w :=
  wedge_pull_eval T hw v

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ}

example (A B C D : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hb : ∀ X Y, B X Y = -B Y X)
    (hc : ∀ X Y, C X Y = -C Y X) (hd : ∀ X Y, D X Y = -D Y X)
    (T : E →L[ℝ] E) (hC : ∀ X Y, C X Y = A (T X) (T Y))
    (hD : ∀ X Y, D X Y = B (T X) (T Y))
    (he : realWedge A ha ^ n = realWedge B hb ^ n) :
    realWedge C hc ^ n = realWedge D hd ^ n :=
  realWedge_pull_eq A B C D ha hb hc hd T hC hD he

example (A B : F →L[ℝ] F →L[ℝ] ℝ) (C D : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hb : ∀ X Y, B X Y = -B Y X)
    (hc : ∀ X Y, C X Y = -C Y X) (hd : ∀ X Y, D X Y = -D Y X)
    (T : E →L[ℝ] F) (hC : ∀ X Y, C X Y = A (T X) (T Y))
    (hD : ∀ X Y, D X Y = B (T X) (T Y)) (s : ℝ)
    (he : realWedge A ha ^ n = Real.exp s • realWedge B hb ^ n) :
    realWedge C hc ^ n = Real.exp s • realWedge D hd ^ n :=
  realWedge_pull_smul A B C D ha hb hc hd T hC hD he
