module
public import MAKH.BTMeasure
public import MAKH.BTTestSpan
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # Polarization of the local Monge–Ampère operator

The derivative is a linear combination of values along positive rays.
All coefficients depend only on the size of the frame. -/
@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory Matrix Polynomial
open scoped ContDiff MatrixOrder ComplexOrder
namespace MAKH.BT
set_option maxHeartbeats 1600000

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def polarWeight (n k : ℕ) : ℂ :=
  (∏ j ∈ (Finset.range (n+1)).erase k, ((k:ℂ) - j))⁻¹ *
    ∑ t ∈ Finset.powersetCard (n+1-(1+1)) ((Finset.range (n+1)).erase k),
      ∏ a ∈ t, (0 - (a:ℂ))

def polarRate (n k : ℕ) : ℝ := (polarWeight n k).re

private theorem linear_polynomial (A B : Mat) (hn : 0 < n) :
    lin A B = ∑ k ∈ Finset.range (n+1), (A + (k:ℝ) • B).det * polarWeight n k := by
  let P := ((X : ℂ[X]) • B.map C + A.map C).det
  have he (s : ℝ) : eval (s:ℂ) P = (A + s • B).det := by
    unfold P
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul, add_comm]
    ring
  have hd : P.degree < ↑(Finset.range (n+1)).card := by
    have h : P.natDegree ≤ n := by simpa only [P,Fintype.card_fin] using natDegree_det_X_add_C_le B A
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))
  have hi : InjOn (fun k : ℕ => (k:ℂ)) ↑(Finset.range (n+1)) :=
    fun _ _ _ _ h => Nat.cast_injective h
  have hs := Lagrange.eval_iterate_derivative_eq_sum hi hd (k:=1) (by simpa using hn) 0
  have ht := (P.hasDerivAt ((0:ℝ):ℂ)).comp_ofReal
  simp only [he,Complex.ofReal_zero] at ht
  rw [← ht.unique (hasDerivAt_det_line A B)]
  simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, one_mul,
    Finset.card_range] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := he i
  rw [Complex.ofReal_natCast] at h
  simp only [h,div_eq_mul_inv,mul_assoc,polarWeight]

theorem linear_polar (hn : 0 < n) {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (lin A B).re = ∑ k ∈ Finset.range (n+1), polarRate n k * (A + (k:ℝ) • B).det.re := by
  rw [linear_polynomial A B hn, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Complex.nonneg_iff.mp (hA.add
    (hB.smul (Nat.cast_nonneg (α:=ℝ) i))).det_nonneg).2
  simp only [Complex.mul_re,← h,zero_mul,sub_zero,polarRate,mul_comm]

theorem lin_self_re (A : Mat) : (lin A A).re = n * A.det.re := by
  simp [lin]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {s : Set E} {u q : E → ℝ} {t : ℝ}

theorem SmoothPSH.ray (hu : SmoothPSH J u s) (hq : SmoothPSH J q s)
    (ht : 0 ≤ t) : SmoothPSH J (u + t • q) s := by
  intro x hx
  have a := (hu x hx).1
  have b := (hq x hx).1
  refine ⟨a.add (b.const_smul t),fun Y => ?_⟩
  have e : fderiv ℝ (u + t • q) =ᶠ[𝓝 x] fderiv ℝ u + t • fderiv ℝ q := by
    filter_upwards [(a.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (b.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y ha hb
    exact ((ha.differentiableAt (by simp)).hasFDerivAt.add
      ((hb.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
  have h := ((a.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.add
    (((b.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)
  unfold Jet.d2
  rw [e.fderiv_eq, h.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  have hu' := (hu x hx).2 Y
  have hq' := (hq x hx).2 Y
  unfold Jet.d2 at hu' hq'
  linarith only [hu',mul_nonneg ht hq']

theorem matrix_ray (J : E →L[ℝ] E) (v : Fin n → E) {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hq : ContDiffAt ℝ 2 q x) (t : ℝ) :
    matrix J v (u + t • q) x = matrix J v u x + t • matrix J v q x := by
  have h := matrix_sub J v (hu.add (hq.const_smul t)) hu
  change matrix J v ((u + t • q) - u) x = _ at h
  rw [add_sub_cancel_left, matrix_smul] at h
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

end MAKH.BT
