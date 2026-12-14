module

public import MAKH.TwoPointTrace
public import MAKH.GeoPathChi
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

@[expose] public section
noncomputable section
open Bundle Module Matrix ExteriorAlgebra TauCeti TauCeti.Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
open MAKH.Intrinsic MAKH.AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private theorem factorial_coeff (n : ℕ) :
    (1/2:ℝ)^n * |frameCoefficient n| = n.factorial := by
  induction n with
  | zero => simp [frameCoefficient]
  | succ n ih =>
    rw [frameCoefficient,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      abs_of_pos (by positivity : (0:ℝ)<n+1),abs_of_pos (by norm_num : (0:ℝ)<2),
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← ih,pow_succ]
    ring

private theorem coframe_gram (T : E ≃L[ℝ] E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (X : Fin (n+n) → E) :
    let D := Fin.append (frameDx T b) (frameDy T b)
    let A := Matrix.of fun i j => D i (X j)
    Aᵀ * A = Matrix.of fun i j => ⟪T.symm (X i),T.symm (X j)⟫ := by
  intro D A
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, ← b.sum_inner_mul_inner, Fintype.sum_sum_type,
    Fin.sum_univ_add]
  simp only [A,D,Matrix.transpose_apply,Matrix.of_apply,Fin.append_left,Fin.append_right,
    frameDx,frameDy,LinearMap.comp_apply,dx,dy,Basis.dualBasis_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  congr 1 <;> refine Finset.sum_congr rfl (fun k _ => ?_) <;> rw [real_inner_comm (T.symm (X i))]

/-- Absolute evaluation on every real tuple, including degenerate tuples.
This fixes the factor n! independently of any choice of orientation. -/
theorem wedge_density [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2*n)
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (X : Fin (n+n) → E) :
    |wedgeEval X (realWedge A hs ^ n)| / n.factorial =
      Real.sqrt (Matrix.of fun i k => A (X i) (j (X k))).det := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj A hs ht hp
  have ho := frameJ_orthogonal j hjj A hs T hT
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  have hu : frameMatrix j A T b = 1 := by
    rw [frameMatrix,pull_metric j A ht T hT,fundamental_matrix _ ho b hb]
  have hgram : (Matrix.of fun i k => A (X i) (j (X k))) =
      Matrix.of fun i k => ⟪T.symm (X i),T.symm (X k)⟫ := by
    ext i k
    simp only [Matrix.of_apply,← hT,T.apply_symm_apply]
  rw [hgram,← coframe_gram T b X,det_mul,det_transpose,← sq,Real.sqrt_sq_eq_abs,
    realWedge_frame j hjj A hs ht T b hb,hu,hermitianForm_unit,smul_pow,frameForm_expansion,
    Finset.prod_const_one,mul_one,ιMulti_mul_ιMulti,map_smul,map_smul,wedgeEval_multi,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n),
    ← mul_assoc,factorial_coeff]
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]

end MAKH.TwoPoint
