module

import MAKH

open MAKH ExteriorAlgebra

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

example (v : Fin n → E) (x : Fin n → Module.Dual ℝ E) :
    wedgeEval v (ιMulti ℝ n x) = (Matrix.of fun i j ↦ x i (v j)).det :=
  wedgeEval_multi v x

example (u v : E) (x y : Module.Dual ℝ E) :
    wedgeEval ![u, v] (ι ℝ x * ι ℝ y) = x u * y v - y u * x v :=
  wedgeEval_two u v x y

example (a : Fin n → ℝ) (X Y : Fin n → ℝ × ℝ) :
    wedgeEval ![X, Y] (torusForm a) = torusPair a X Y :=
  torusForm_eval a X Y

example (n : ℕ) : frameCoefficient n ≠ 0 :=
  frameCoefficient_ne_zero n

example (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    (frameForm x y a) ^ n = (frameCoefficient n * ∏ i, a i) •
      (ιMulti ℝ n x * ιMulti ℝ n y) :=
  frameForm_expansion x y a

-- The diagonal calculation in Section 2.
example (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    (frameForm x y a) ^ n = (∏ i, a i) • (frameForm x y (fun _ ↦ 1)) ^ n :=
  frameForm_pow x y a

example (n : ℕ) : (torusForm (fun _ : Fin n ↦ 1)) ^ n ≠ 0 :=
  torusForm_unit_pow_ne_zero n

example (a : Fin n → ℝ) :
    (torusForm a) ^ n = (∏ i, a i) • (torusForm (fun _ : Fin n ↦ 1)) ^ n :=
  torusForm_pow a

-- The perturbation in Section 5, with the first factor allowed to vary.
example (i : Fin n) (B : ℝ) :
    (torusRankOne i B) ^ n = (1 + B) • (torusForm (fun _ : Fin n ↦ 1)) ^ n :=
  torusRankOne_pow i B

example (i : Fin n) {B : ℝ} (hB : 0 < 1 + B) :
    (torusRankOne i B) ^ n ≠ 0 :=
  torusRankOne_pow_ne_zero i hB

example {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {X : Fin n → ℝ × ℝ} (hX : X ≠ 0) :
    0 < torusPair a X (fun j ↦ (-(X j).2, (X j).1)) :=
  torusPair_pos ha hX

example (i : Fin n) {B : ℝ} (hB : 0 < 1 + B) {X : Fin n → ℝ × ℝ} (hX : X ≠ 0) :
    0 < wedgeEval ![X, fun j ↦ (-(X j).2, (X j).1)] (torusRankOne i B) :=
  torusRankOne_pos i hB hX
