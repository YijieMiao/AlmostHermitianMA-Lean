module

public import MAKH.WedgeBase
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Highest wedge of a diagonal Hermitian form

First we prove the normalization of the evaluation map, then expand
the n-th power by induction in the exterior algebra. The proof of
nonvanishing uses evaluation against the explicit dual coordinate
basis and works even at dimension zero.
-/

namespace MAKH

open ExteriorAlgebra

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation of the degree-k component on a k-tuple of tangent vectors.
On products of linear forms we prove the alternating determinant rule below. -/
noncomputable def wedgeEval (v : Fin n → E) :
    ExteriorAlgebra ℝ (Module.Dual ℝ E) →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating (fun m ↦ if h : m = n then
    h.symm ▸ (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).compLinearMap
      (LinearMap.pi fun j ↦ (Module.Dual.eval ℝ E) (v j)) else 0)

/-- Evaluation agrees with the ordinary wedge evaluation of covectors. -/
theorem wedgeEval_multi (v : Fin n → E) (x : Fin n → Module.Dual ℝ E) :
    wedgeEval v (ιMulti ℝ n x) = (Matrix.of fun i j ↦ x i (v j)).det := by
  rw [wedgeEval, liftAlternating_apply_ιMulti, dite_eq_left rfl]
  rfl

theorem wedgeEval_two (u v : E) (x y : Module.Dual ℝ E) :
    wedgeEval ![u, v] (ι ℝ x * ι ℝ y) = x u * y v - y u * x v := by
  have h := wedgeEval_multi ![u, v] ![x, y]
  rw [Matrix.det_fin_two] at h
  simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one] at h
  rw [mul_comm (y u)]
  exact h

/-- Coordinate realization as a real alternating two-form. -/
theorem torusForm_eval (a : Fin n → ℝ) (X Y : Fin n → ℝ × ℝ) :
    wedgeEval ![X, Y] (torusForm a) = torusPair a X Y := by
  simp only [torusForm, frameForm, map_sum, map_smul, wedgeEval_two, smul_eq_mul]
  rfl

private theorem wedge_pair_comm (x y z : Module.Dual ℝ E) :
    Commute (ι ℝ x * ι ℝ y) (ι ℝ z) := by
  have swap (a b : Module.Dual ℝ E) : ι ℝ a * ι ℝ b = -(ι ℝ b * ι ℝ a) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap a b)
  show _ * _ = _ * _
  rw [mul_assoc, swap y z, mul_neg, ← mul_assoc, swap x z, neg_mul, neg_neg, mul_assoc]

private theorem wedge_pair_sq_zero (x y : Module.Dual ℝ E) (c : ℝ) :
    (c • (ι ℝ x * ι ℝ y)) * (c • (ι ℝ x * ι ℝ y)) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, (wedge_pair_comm x y x).eq,
    ← mul_assoc, ι_sq_zero, zero_mul, zero_mul, smul_zero, smul_zero]

private theorem wedge_binomial {X Y : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hc : Commute X Y) (hz : X * X = 0) (k : ℕ) :
    (X + Y) ^ (k + 1) = ((k : ℝ) + 1) • (X * Y ^ k) + Y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (X + Y) (k + 1), ih, mul_add, mul_smul_comm, add_mul, ← mul_assoc,
      hz, zero_mul, zero_add, ← mul_assoc Y X, hc.symm.eq, mul_assoc, ← pow_succ',
      add_mul, ← pow_succ', Nat.cast_succ, add_smul (_ + 1), one_smul, add_assoc _ (X * Y ^ (k+1))]

private theorem frameForm_step (x y : Fin (n + 1) → Module.Dual ℝ E)
    (a : Fin (n + 1) → ℝ) (k : ℕ) :
    let T := frameForm (Matrix.vecTail x) (Matrix.vecTail y) (Matrix.vecTail a)
    (frameForm x y a) ^ (k + 1) = ((k : ℝ) + 1) •
      (((2 * a 0) • (ι ℝ (x 0) * ι ℝ (y 0))) * T ^ k) + T ^ (k + 1) := by
  intro T
  rw [frameForm, Fin.sum_univ_succ]
  apply wedge_binomial _ (wedge_pair_sq_zero _ _ _)
  apply Commute.sum_right
  intro i _
  exact (((wedge_pair_comm _ _ _).mul_right
    (wedge_pair_comm _ _ _)).smul_left _).smul_right _

private theorem frameForm_nilpotent (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    (frameForm x y a) ^ (n + 1) = 0 := by
  induction n with
  | zero => simp [frameForm]
  | succ n ih =>
    have h := ih (Matrix.vecTail x) (Matrix.vecTail y) (Matrix.vecTail a)
    rw [frameForm_step, pow_succ _ (n + 1), h, zero_mul, mul_zero, smul_zero, add_zero]

/-- Coefficient of the ordered wedge dx₁∧⋯∧dxₙ∧dy₁∧⋯∧dyₙ. Each added
pair contributes the number of positions, a 2, and a reordering sign. -/
noncomputable def frameCoefficient : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + 1) * 2 * (-1) ^ n * frameCoefficient n

theorem frameCoefficient_ne_zero (n : ℕ) : frameCoefficient n ≠ 0 := by
  induction n with
  | zero => simp [frameCoefficient]
  | succ n ih =>
    rw [frameCoefficient]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by norm_num))
      (pow_ne_zero _ (by norm_num))) ih

/-- The top wedge expansion is obtained by multiplying in the exterior algebra.
It holds even for linearly dependent covectors or vanishing coefficients. -/
theorem frameForm_expansion (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    (frameForm x y a) ^ n = (frameCoefficient n * ∏ i, a i) •
      (ιMulti ℝ n x * ιMulti ℝ n y) := by
  induction n with
  | zero => simp [frameCoefficient]
  | succ n ih =>
    have hs := ι_mul_ιMulti_anticomm ℝ (y 0) (Matrix.vecTail x)
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ] at hs
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at hs
    rw [frameForm_step, frameForm_nilpotent, add_zero, ih, ιMulti_succ_apply x,
      ιMulti_succ_apply y, smul_mul_assoc, mul_smul_comm, mul_assoc (ι ℝ (x 0)),
      ← mul_assoc (ι ℝ (y 0)), hs, smul_mul_assoc, mul_smul_comm,
      frameCoefficient, Fin.prod_univ_succ]
    simp only [smul_smul, mul_assoc, Matrix.vecTail, Function.comp_apply]
    congr 1
    ring

theorem frameForm_pow (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    (frameForm x y a) ^ n = (∏ i, a i) • (frameForm x y (fun _ ↦ 1)) ^ n := by
  rw [frameForm_expansion, frameForm_expansion, Finset.prod_const_one, mul_one, smul_smul,
    mul_comm]

private theorem torus_dual_volume_ne_zero (n : ℕ) :
    ιMulti ℝ n torusDx * ιMulti ℝ n torusDy ≠ 0 := by
  let u : Fin n → Fin n → ℝ × ℝ := fun i : Fin n ↦ Pi.single i ((1, 0) : ℝ × ℝ)
  let v : Fin n → Fin n → ℝ × ℝ := fun i : Fin n ↦ Pi.single i ((0, 1) : ℝ × ℝ)
  let d := Fin.append (torusDx (n := n)) (torusDy (n := n))
  let w := Fin.append u v
  have hne (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have h : Matrix.of (fun i j ↦ d i (w j)) = (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [d, w, Fin.append_left, Fin.append_right,
        (Fin.castAdd_injective n n).eq_iff, (Fin.natAdd_injective n n).eq_iff,
        ite_eq_right (hne _ _), ite_eq_right (hne _ _).symm] <;>
      simp [u, v, torusDx, torusDy, Pi.single_apply] <;>
      split <;> rfl
  rw [ιMulti_mul_ιMulti]
  intro hz
  have he := wedgeEval_multi w d
  rw [h, Matrix.det_one, show ιMulti ℝ (n + n) d = 0 from hz, map_zero] at he
  exact zero_ne_one he

/-- The standard volume form is genuinely nonzero, in all dimensions. -/
theorem torusForm_unit_pow_ne_zero (n : ℕ) :
    (torusForm (fun _ : Fin n ↦ 1)) ^ n ≠ 0 := by
  rw [torusForm, frameForm_expansion, Finset.prod_const_one, mul_one]
  exact smul_ne_zero (frameCoefficient_ne_zero n) (torus_dual_volume_ne_zero n)

theorem torusForm_pow (a : Fin n → ℝ) :
    (torusForm a) ^ n = (∏ i, a i) • (torusForm (fun _ : Fin n ↦ 1)) ^ n :=
  frameForm_pow torusDx torusDy a

theorem torusRankOne_pow (i : Fin n) (B : ℝ) :
    (torusRankOne i B) ^ n = (1 + B) • (torusForm (fun _ : Fin n ↦ 1)) ^ n := by
  rw [torusRankOne, torusForm_pow]
  simp

theorem torusRankOne_pow_ne_zero (i : Fin n) {B : ℝ} (hB : 0 < 1 + B) :
    (torusRankOne i B) ^ n ≠ 0 := by
  rw [torusRankOne_pow]
  exact smul_ne_zero hB.ne' (torusForm_unit_pow_ne_zero n)

/-- Strict positivity on (X,JX), in the convention J(u,v)=(-v,u). -/
theorem torusPair_pos {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {X : Fin n → ℝ × ℝ} (hX : X ≠ 0) :
    0 < torusPair a X (fun j ↦ (-(X j).2, (X j).1)) := by
  have h (i : Fin n) : (X i).1 * (X i).1 - (X i).2 * -(X i).2 =
      (X i).1 ^ 2 + (X i).2 ^ 2 := by ring
  unfold torusPair
  simp_rw [h]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_pos (by norm_num) (ha i)).le
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hX
  refine ⟨i, Finset.mem_univ _, mul_pos (mul_pos (by norm_num) (ha i)) ?_⟩
  by_cases hx : (X i).1 = 0
  · have hy : (X i).2 ≠ 0 := fun he ↦ hi (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

/-- Positivity of the rank-one perturbation as evaluated in the exterior algebra. -/
theorem torusRankOne_pos (i : Fin n) {B : ℝ} (hB : 0 < 1 + B)
    {X : Fin n → ℝ × ℝ} (hX : X ≠ 0) :
    0 < wedgeEval ![X, fun j ↦ (-(X j).2, (X j).1)] (torusRankOne i B) := by
  rw [torusRankOne, torusForm_eval]
  apply torusPair_pos _ hX
  intro j
  split
  · exact hB
  · exact zero_lt_one

end MAKH
