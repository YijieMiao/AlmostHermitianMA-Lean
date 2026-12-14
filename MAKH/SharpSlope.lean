module

public import MAKH.FrozenOperator

@[expose] public section

open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [DecidableEq ι]
  {κ η : ℝ}

def pair (a N : Matrix d d ℝ) : ℝ := ∑ i, ∑ j, a i j * N i j

def slope (T : Matrix ι ι ℂ) (P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ) : Matrix d d ℝ :=
  Matrix.of fun i j => (T⁻¹ * P (Matrix.single i j 1)).trace.re

theorem slope_apply (T : Matrix ι ι ℂ) (P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ)
    (N : Matrix d d ℝ) : pair (slope T P) N = (T⁻¹ * P N).trace.re := by
  have he : (∑ i, ∑ j, N i j • Matrix.single i j (1:ℝ)) = N := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv => rhs; rw [← he]
  simp only [pair, slope, Matrix.of_apply, map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  simp only [mul_comm]

theorem supporting (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ)
    (W : Matrix d ι ℂ) {H : Matrix d d ℝ} (hw : E + project W H ∈ window ι κ)
    (N : Matrix d d ℝ) :
    op κ E W N - op κ E W H ≤ pair (slope (E + project W H) (project W)) (N - H) := by
  have h : op κ E W N ≤ support (E + project W H) (E + project W N) :=
    (extend_isLeast hκ h₁ _).2 ⟨_, hw, rfl⟩
  rw [op_exact hκ h₁ E W hw, slope_apply, map_sub]
  rw [support, add_sub_add_left_eq_sub] at h
  exact sub_le_iff_le_add'.mpr h

theorem rank_one_lower (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ)
    (W : Matrix d ι ℂ) {H : Matrix d d ℝ} (hw : E + project W H ∈ window ι κ)
    (hg : (gram W).map Complex.ofReal ∈ window d η) (ξ : EuclideanSpace ℝ d) :
    κ * (η / 2) * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (slope (E + project W H) (project W) *ᵥ ξ.ofLp) := by
  let N := vecMulVec ξ.ofLp ξ.ofLp
  have hn : N.PosSemidef := by simpa [N] using posSemidef_vecMulVec_self_star ξ.ofLp
  have ht : N.trace = ‖ξ‖ ^ 2 := by
    simp [N, trace_vecMulVec, dotProduct, EuclideanSpace.norm_sq_eq, sq_abs, ← sq]
  have h := (op_elliptic hκ h₁ E hg H hn).1.trans (supporting hκ h₁ E W hw (H+N))
  rw [ht, add_sub_cancel_left] at h
  apply h.trans
  apply le_of_eq
  simp only [pair, N, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq d] in
theorem pair_bound {a N : Matrix d d ℝ} {b c : ℝ}
    (ha : ∀ i j, |a i j| ≤ b) (hn : ∀ i j, |N i j| ≤ c) :
    |pair a N| ≤ (Fintype.card d : ℝ)^2 * b * c := by
  calc
    _ ≤ ∑ _i : d, ∑ _j : d, b * c := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (ha i j) (hn i j) (abs_nonneg _) ((abs_nonneg _).trans (ha i j))
    _ = _ := by simp; ring

omit [DecidableEq d] in
theorem bilinear_bound {a : Matrix d d ℝ} {b : ℝ} (ha : ∀ i j, |a i j| ≤ b)
    (v w : EuclideanSpace ℝ d) :
    |v.ofLp ⬝ᵥ (a *ᵥ w.ofLp)| ≤ (Fintype.card d : ℝ)^2 * b * ‖v‖ * ‖w‖ := by
  have h := pair_bound (N := vecMulVec v.ofLp w.ofLp) ha (c := ‖v‖ * ‖w‖)
    (fun i j => by
      rw [vecMulVec_apply, ← Real.norm_eq_abs, norm_mul]
      exact mul_le_mul (v.norm_apply_le i) (w.norm_apply_le j) (norm_nonneg _) (norm_nonneg _))
  rw [mul_assoc _ ‖v‖]
  convert h using 2
  simp only [pair, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end MAKH.Sharp
