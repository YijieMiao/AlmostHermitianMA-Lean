module

public import MAKH.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Function

@[expose] public section

/-!
# The logarithmic determinant along real lines

Section 2, lines 302–314, over both ℝ and ℂ, and the contact-set
midpoint inequality of lines 410–419. The relative eigenvalues are
those of the Hermitian sandwich with the positive square root of
the inverse, computed using the continuous functional calculus.
-/

namespace MAKH

open Matrix Unitary Filter Topology
open scoped ComplexOrder MatrixOrder

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The normalized Hermitian direction with `R = sqrt(A⁻¹)`. -/
theorem log_line_hermitian (A : Matrix ι ι 𝕜) {E : Matrix ι ι 𝕜} (hE : E.IsHermitian) :
    (CFC.sqrt A⁻¹ * E * CFC.sqrt A⁻¹).IsHermitian := by
  have hr : star (CFC.sqrt A⁻¹) = CFC.sqrt A⁻¹ :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  change star _ = _
  rw [star_mul, star_mul, hr, show star E = E from hE, mul_assoc]

private theorem log_line_normalize {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    CFC.sqrt A⁻¹ * A * CFC.sqrt A⁻¹ = 1 := by
  have h := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt A⁻¹) := isUnit_of_mul_isUnit_right
    (show IsUnit (CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹) by rw [h]; exact hA.inv.isUnit)
  apply hu.mul_left_cancel
  rw [← mul_assoc, ← mul_assoc, h, Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), one_mul, mul_one]

private theorem log_line_identity_det {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (s : ℝ) :
    (1 + s • M).det = RCLike.ofReal (∏ i, (1 + s * hM.eigenvalues i)) := by
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  have hd : star U * M * U = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    exact h
  have hu : star U * U = 1 := hM.eigenvectorUnitary.property.1
  have h : (star U * (1 + s • M) * U).det = (1 + s • M).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (star U).det, mul_assoc,
      ← Matrix.det_mul, hu, det_one, mul_one]
  rw [← h, mul_add, add_mul, mul_one, hu, mul_smul_comm, smul_mul_assoc, hd,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.det_diagonal, RCLike.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_mul, Pi.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
  rfl

/-- Exact determinant polynomial on every real line, including singular points. -/
theorem log_line_det {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) (s : ℝ) :
    RCLike.re (A + s • E).det =
      RCLike.re A.det * ∏ i, (1 + s * (log_line_hermitian A hE).eigenvalues i) := by
  let R := CFC.sqrt A⁻¹
  have h1 : R * A * R = 1 := log_line_normalize hA
  have h2 : R * (A + s • E) * R = 1 + s • (R * E * R) := by
    rw [mul_add, add_mul, h1, mul_smul_comm, smul_mul_assoc]
  have hd : (A + s • E).det = A.det * (1 + s • (R * E * R)).det := by
    rw [← h2]
    calc
      _ = (R * A * R).det * (A + s • E).det := by rw [h1, det_one, one_mul]
      _ = _ := by simp only [Matrix.det_mul]; ac_rfl
  rw [hd, log_line_identity_det (log_line_hermitian A hE), RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]

omit [DecidableEq ι] in
private theorem log_line_small {μ : ι → ℝ} :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 0 < 1 + s * μ i := by
  rw [Filter.eventually_all]
  intro i
  have hc : ContinuousAt (fun s : ℝ ↦ 1 + s * μ i) 0 := by fun_prop
  exact hc.tendsto.eventually (eventually_gt_nhds (by simp))

/-- Expansion of the real logarithmic determinant for small real parameters. -/
theorem log_line_expand {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    ∀ᶠ s : ℝ in 𝓝 0, Real.log (RCLike.re (A + s • E).det) =
      Real.log (RCLike.re A.det) +
      ∑ i, Real.log (1 + s * (log_line_hermitian A hE).eigenvalues i) := by
  filter_upwards [log_line_small (μ := (log_line_hermitian A hE).eigenvalues)] with s hs
  rw [log_line_det hA hE, Real.log_mul (RCLike.pos_iff.mp hA.det_pos).1.ne'
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hs i).ne')),
    Real.log_prod (fun i _ ↦ (hs i).ne')]

private theorem log_line_local_deriv {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    let μ := (log_line_hermitian A hE).eigenvalues
    ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ ↦ Real.log (RCLike.re (A + t • E).det))
      (∑ i, μ i / (1 + s * μ i)) s := by
  intro μ
  filter_upwards [log_line_small (μ := μ),
    eventually_eventually_nhds.mpr (log_line_expand hA hE)] with s hs hlog
  have hd (i : ι) : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * μ i))
      (μ i / (1 + s * μ i)) s := by
    have h := (((hasDerivAt_id' s).mul_const (μ i)).const_add 1).log (hs i).ne'
    simpa only [one_mul] using h
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)
  exact (hsum.const_add (Real.log (RCLike.re A.det))).congr_of_eventuallyEq hlog

/-- Exact first derivative in an arbitrary Hermitian direction. -/
theorem log_line_deriv {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (fun s : ℝ ↦ Real.log (RCLike.re (A + s • E).det))
      (RCLike.re (A⁻¹ * E).trace) 0 := by
  have ht := (log_line_hermitian A hE).trace_eq_sum_eigenvalues
  rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg,
    ← RCLike.ofReal_sum] at ht
  rw [ht, RCLike.ofReal_re]
  simpa using (log_line_local_deriv hA hE).self_of_nhds

/-- The derivative of the derivative at zero is minus the sum of squares. -/
theorem log_line_second {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (deriv (fun s : ℝ ↦ Real.log (RCLike.re (A + s • E).det)))
      (-(∑ i, (log_line_hermitian A hE).eigenvalues i ^ 2)) 0 := by
  let μ := (log_line_hermitian A hE).eigenvalues
  have hd (i : ι) : HasDerivAt (fun s : ℝ ↦ μ i / (1 + s * μ i)) (-(μ i ^ 2)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (μ i)).div
      (((hasDerivAt_id' (0 : ℝ)).mul_const (μ i)).const_add 1) (by simp)
    simpa [Pi.div_def, sq] using h
  rw [← Finset.sum_neg_distrib]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)).congr_of_eventuallyEq
    ((log_line_local_deriv hA hE).mono fun _ h ↦ h.deriv)

/-- The supporting plane at A bounds the logarithmic determinant of B. -/
theorem log_line_support {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) ≤
      RCLike.re (A⁻¹ * (B - A)).trace := by
  let R := CFC.sqrt A⁻¹
  let M := R * B * R
  have hr : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg
  have hr' : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hu : IsUnit R := isUnit_of_mul_isUnit_right
    (show IsUnit (R * R) by rw [hr]; exact hA.inv.isUnit)
  have hM : M.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hB
    rw [hr'] at h
    exact h
  have hd : B.det = A.det * M.det := by
    calc
      _ = (R * A * R).det * B.det := by rw [show R * A * R = 1 from log_line_normalize hA,
        det_one, one_mul]
      _ = _ := by unfold M; simp only [Matrix.det_mul]; ac_rfl
  have hlog : Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) =
      Real.log (RCLike.re M.det) := by
    rw [hd, RCLike.mul_re, (RCLike.pos_iff.mp hA.det_pos).2, zero_mul, sub_zero,
      Real.log_mul (RCLike.pos_iff.mp hA.det_pos).1.ne'
        (RCLike.pos_iff.mp hM.det_pos).1.ne', add_sub_cancel_left]
  have ht : (A⁻¹ * (B - A)).trace = (M - 1).trace := by
    rw [mul_sub, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      trace_sub, trace_sub, show M = R * B * R from rfl, Matrix.trace_mul_cycle, hr]
  rw [hlog, ht, hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod,
    RCLike.ofReal_re, Real.log_prod (fun i _ ↦ (hM.eigenvalues_pos i).ne'), trace_sub,
    hM.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, trace_one, map_sub,
    RCLike.ofReal_re]
  simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))

/-- Concavity on the whole open cone of positive definite matrices over ℝ or ℂ. -/
theorem log_line_concave :
    ConcaveOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ Real.log (RCLike.re A.det)) := by
  have hc : Convex ℝ {A : Matrix ι ι 𝕜 | A.PosDef} := by
    intro X hX Y hY a b ha hb hab
    change X.PosDef at hX
    change Y.PosDef at hY
    change (a • X + b • Y).PosDef
    rcases ha.eq_or_lt with h | h
    · have hb' : b = 1 := by linarith only [h, hab]
      simpa [← h, hb'] using hY
    exact (hX.smul h).add_posSemidef (hY.posSemidef.smul hb)
  refine ⟨hc, ?_⟩
  intro X hX Y hY a b ha hb hab
  let Z := a • X + b • Y
  have hZ : Z.PosDef := hc hX hY ha hb hab
  let F : Matrix ι ι 𝕜 →ₗ[ℝ] ℝ := RCLike.reCLM.toLinearMap.comp
    ((Matrix.traceLinearMap ι ℝ 𝕜).comp (LinearMap.mulLeft ℝ Z⁻¹))
  have hx : Real.log (RCLike.re X.det) - Real.log (RCLike.re Z.det) ≤ F (X - Z) :=
    log_line_support hZ hX
  have hy : Real.log (RCLike.re Y.det) - Real.log (RCLike.re Z.det) ≤ F (Y - Z) :=
    log_line_support hZ hY
  have hF : a * F (X - Z) + b * F (Y - Z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
      smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact (congrArg F (sub_self Z)).trans (map_zero F)
  change a * Real.log (RCLike.re X.det) + b * Real.log (RCLike.re Y.det) ≤
    Real.log (RCLike.re Z.det)
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    hF, congrArg (fun x ↦ x * Real.log (RCLike.re Z.det)) hab]

/-- Section 2, lines 302–303. No commutativity assumption on A and B. -/
theorem log_line_relative_spectrum {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hab : A ≤ B) :
    ∃ h : (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹).IsHermitian,
      (∀ i, 1 ≤ h.eigenvalues i) ∧ A.det ≤ B.det := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef (Matrix.le_iff.mp hab)
  let R := CFC.sqrt A⁻¹
  let M := R * B * R
  have hr : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hM : M.IsHermitian := log_line_hermitian A hB.isHermitian
  have h1 : R * A * R = 1 := log_line_normalize hA
  have hle : 1 ≤ M := by
    have h := star_left_conjugate_le_conjugate hab R
    rw [hr, h1] at h
    exact h
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  have hd : star U * M * U = Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    exact h
  have hu : star U * U = 1 := hM.eigenvectorUnitary.property.1
  have hμ (i : ι) : 1 ≤ hM.eigenvalues i := by
    have h := star_left_conjugate_le_conjugate hle U
    rw [hd, mul_one, hu] at h
    have hi := (Matrix.le_iff.mp h).diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      sub_nonneg, Function.comp_apply, ← RCLike.ofReal_one, RCLike.ofReal_le_ofReal] at hi
    exact hi
  refine ⟨hM, hμ, ?_⟩
  have hb : B.det = A.det * M.det := by
    calc
      _ = (R * A * R).det * B.det := by rw [h1, det_one, one_mul]
      _ = _ := by unfold M; simp only [Matrix.det_mul]; ac_rfl
  have hmd : 1 ≤ M.det := by
    rw [hM.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, ← RCLike.ofReal_one,
      RCLike.ofReal_le_ofReal]
    exact Finset.one_le_prod₀ (fun i _ ↦ hμ i)
  rw [hb]
  exact le_mul_of_one_le_right hA.det_pos.le hmd

/-- The midpoint comparison for a positive definite real matrix. -/
theorem log_line_orthogonal {S J : Matrix ι ι ℝ} (hS : S.PosDef) (hJ : Jᵀ * J = 1) :
    Real.log S.det ≤ Real.log ((1 / 2 : ℝ) • (S + Jᵀ * S * J)).det := by
  have hj : star J = Jᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hu : IsUnit J := isUnit_of_mul_isUnit_right (show IsUnit (Jᵀ * J) by
    rw [hJ]; exact isUnit_one)
  have ht := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hS
  rw [hj] at ht
  have hd : (Jᵀ * S * J).det = S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm Jᵀ.det, mul_assoc,
      ← Matrix.det_mul, hJ, Matrix.det_one, mul_one]
  have h := (log_line_concave (ι := ι) (𝕜 := ℝ)).2 hS ht
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [RCLike.re_to_real, smul_eq_mul, hd, ← smul_add] at h
  linarith only [h]

/-- Real determinant comparison at a contact point, including singular S, by
regularizing with `S + δI` and taking `δ ↓ 0` as in lines 410–419. -/
theorem det_orthogonal_midpoint {S J : Matrix ι ι ℝ} (hS : S.PosSemidef) (hJ : Jᵀ * J = 1) :
    S.det ≤ ((1 / 2 : ℝ) • (S + Jᵀ * S * J)).det := by
  let P := fun δ : ℝ ↦ S + δ • (1 : Matrix ι ι ℝ)
  let Q := fun δ : ℝ ↦ (1 / 2 : ℝ) • (P δ + Jᵀ * P δ * J)
  have cP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have cQ : Continuous Q := by
    unfold Q
    fun_prop
  have h : (fun δ ↦ (P δ).det) ≤ᶠ[𝓝[>] (0 : ℝ)] (fun δ ↦ (Q δ).det) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hP : (P δ).PosDef := by
      unfold P
      rw [add_comm]
      exact (Matrix.PosDef.one.smul (show 0 < δ from hδ)).add_posSemidef hS
    have hQ : (Q δ).PosDef := by
      exact (hP.add_posSemidef (by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial J]
        exact hP.posSemidef.conjTranspose_mul_mul_same J)).smul (by norm_num : (0 : ℝ) < 1 / 2)
    exact (Real.log_le_log_iff hP.det_pos hQ.det_pos).mp (log_line_orthogonal hP hJ)
  have hb := le_of_tendsto_of_tendsto
    ((cP.matrix_det.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((cQ.matrix_det.tendsto 0).mono_left nhdsWithin_le_nhds) h
  simpa [Q, P] using hb

/-- In the same neighborhood the line is in the positive definite cone.
In particular the logarithm used for the expansion is on its positive branch. -/
theorem log_line_pos_near {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    ∀ᶠ s : ℝ in 𝓝 0, (A + s • E).PosDef := by
  let R := CFC.sqrt A⁻¹
  let M := R * E * R
  have hr : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hv : IsUnit R := isUnit_of_mul_isUnit_right
    (show IsUnit (R * R) by
      rw [show R * R = A⁻¹ from CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg]
      exact hA.inv.isUnit)
  have hm : M.IsHermitian := log_line_hermitian A hE
  let U : Matrix ι ι 𝕜 := hm.eigenvectorUnitary
  have hu : star U * U = 1 := hm.eigenvectorUnitary.property.1
  have hu' : IsUnit U := isUnit_of_mul_isUnit_right
    (show IsUnit (star U * U) by rw [hu]; exact isUnit_one)
  have hd : star U * M * U = Matrix.diagonal (RCLike.ofReal ∘ hm.eigenvalues) := by
    have h := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    exact h
  filter_upwards [log_line_small (μ := hm.eigenvalues)] with s hs
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hv).mp
  rw [hr, mul_add, add_mul, show R * A * R = 1 from log_line_normalize hA,
    mul_smul_comm, smul_mul_assoc]
  change (1 + s • M).PosDef
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hu').mp
  rw [mul_add, add_mul, mul_one, hu, mul_smul_comm, smul_mul_assoc, hd,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  apply Matrix.PosDef.diagonal
  intro i
  have h : (0 : 𝕜) < RCLike.ofReal (1 + s * hm.eigenvalues i) :=
    RCLike.ofReal_pos.mpr (hs i)
  rw [RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_mul] at h
  rw [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
  exact h

end MAKH
