module

import MAKH

open MAKH ExteriorAlgebra

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

example (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    frameForm x y a = ∑ i, (2 * a i) • (ι ℝ (x i) * ι ℝ (y i)) := rfl

example (i : Fin n) (X : Fin n → ℝ × ℝ) : torusDx i X = (X i).1 := rfl

example (i : Fin n) (X : Fin n → ℝ × ℝ) : torusDy i X = (X i).2 := rfl

example (a : Fin n → ℝ) :
    torusForm a = ∑ i, (2 * a i) • (ι ℝ (torusDx i) * ι ℝ (torusDy i)) := rfl

example (a : Fin n → ℝ) (X Y : Fin n → ℝ × ℝ) :
    torusPair a X Y = ∑ i, (2 * a i) * ((X i).1 * (Y i).2 - (X i).2 * (Y i).1) := rfl

example (i : Fin n) (B : ℝ) :
    torusRankOne i B = torusForm (fun j ↦ if j = i then 1 + B else 1) := rfl
