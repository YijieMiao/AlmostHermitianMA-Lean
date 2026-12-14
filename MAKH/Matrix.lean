module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Relative determinant deficit

The matrix step in the proof of the variance estimate, Section 3.3 of the
Monge–Ampère paper. We use the Loewner order, and take the real logarithm of
the real part of a positive Hermitian determinant. The two matrices need not
commute, and we never choose a common quantitative lower eigenvalue bound.
-/

namespace MAKH

open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Logarithmic determinant in a unitary eigenbasis. -/
theorem matrix_log_det_eq_sum {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Real.log A.det.re = ∑ i, Real.log (hA.isHermitian.eigenvalues i) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  exact Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne')

/-- Determinant transformation in Section 3.2. -/
theorem matrix_det_congruence (A T : Matrix ι ι ℂ) :
    (star T * A * T).det = A.det * (↑(‖T.det‖ ^ 2) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ac_rfl

/-- The logarithmic form of the determinant transformation. -/
theorem matrix_log_det_congruence {A T : Matrix ι ι ℂ}
    (hA : A.PosDef) (hT : IsUnit T) :
    Real.log (star T * A * T).det.re = Real.log A.det.re + 2 * Real.log ‖T.det‖ := by
  have ht : ‖T.det‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det T).mp hT).ne_zero
  rw [matrix_det_congruence, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Real.log_mul (Complex.pos_iff.mp hA.det_pos).1.ne' (pow_ne_zero _ ht),
    Real.log_pow, Nat.cast_ofNat]

/-- The change of scale `c = 1 + λD` in the proof of Lemma 3.3. -/
theorem matrix_log_det_smul {A : Matrix ι ι ℂ} {c : ℝ} (hA : A.PosDef) (hc : 0 < c) :
    Real.log (c • A).det.re = Real.log A.det.re + Fintype.card ι * Real.log c := by
  rw [Matrix.det_smul_of_tower, Complex.smul_re, smul_eq_mul,
    Real.log_mul (pow_ne_zero _ hc.ne') (Complex.pos_iff.mp hA.det_pos).1.ne',
    Real.log_pow, add_comm]

private theorem matrix_normalizing_basis {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    ∃ V : (Matrix ι ι ℂ)ˣ, B = star (V : Matrix ι ι ℂ) * V := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  have hu : IsUnit R := isUnit_of_mul_isUnit_right (hR ▸ hB.isUnit : IsUnit (star R * R))
  obtain ⟨V, rfl⟩ := hu
  exact ⟨V, hR⟩

/-- A supporting affine functional for the concave logarithmic determinant.
The proof reduces the inequality to `log x ≤ x - 1` in a Gram basis of B. -/
theorem matrix_log_det_support {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hB : B.PosDef) :
    Real.log N.det.re - Real.log B.det.re ≤ (B⁻¹ * (N - B)).trace.re := by
  obtain ⟨V, hR⟩ := matrix_normalizing_basis hB
  let T := (↑(V⁻¹) : Matrix ι ι ℂ)
  let A := star T * N * T
  have hu : IsUnit T := Units.isUnit V⁻¹
  have ht : (V : Matrix ι ι ℂ) * T = 1 := V.mul_inv
  have ht' : T * (V : Matrix ι ι ℂ) = 1 := V.inv_mul
  have hA : A.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hN
  have hI : star T * B * T = 1 := by
    rw [hR, ← mul_assoc, ← star_mul, ht, star_one, one_mul, ht]
  have hinv : B⁻¹ = T * star T := by
    apply Matrix.inv_eq_left_inv
    rw [hR, mul_assoc, ← mul_assoc (star T), ← star_mul, ht, star_one, one_mul, ht']
  have hlog : Real.log A.det.re = Real.log N.det.re - Real.log B.det.re := by
    have h := matrix_log_det_congruence hB hu
    rw [hI, det_one, Complex.one_re, Real.log_one] at h
    unfold A
    rw [matrix_log_det_congruence hN hu]
    linarith only [h]
  have htr : (B⁻¹ * (N - B)).trace = (A - 1).trace := by
    rw [hinv, ← Matrix.trace_mul_cycle (star T) (N - B) T, mul_sub, sub_mul, hI]
  rw [← hlog, htr, matrix_log_det_eq_sum hA, Matrix.trace_sub, Matrix.trace_one,
    hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
  simpa [Finset.sum_sub_distrib, RCLike.ofReal_eq_complex_ofReal] using hsum

/-- Nonnegativity of the log ratio in Lemma 3.3, by the supporting inequality
and positivity of the trace of a positive semidefinite congruence. -/
theorem matrix_log_det_ratio_nonneg {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hNB : N ≤ B) :
    0 ≤ Real.log (B.det.re / N.det.re) := by
  have hB : B.PosDef := by
    simpa using hN.add_posSemidef (Matrix.le_iff.mp hNB)
  obtain ⟨V, hv⟩ := matrix_normalizing_basis hB.inv
  have h₀ := (Matrix.le_iff.mp hNB).mul_mul_conjTranspose_same (V : Matrix ι ι ℂ)
  have h₁ := (Complex.le_def.mp h₀.trace_nonneg).1
  rw [← Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, ← hv, Complex.zero_re] at h₁
  have h₂ := matrix_log_det_support hN hB
  rw [← neg_sub B N, mul_neg, Matrix.trace_neg, Complex.neg_re] at h₂
  rw [Real.log_div (Complex.pos_iff.mp hB.det_pos).1.ne'
    (Complex.pos_iff.mp hN.det_pos).1.ne']
  linarith only [h₁, h₂]

/-- Deficit of a positive Hermitian contraction from the identity, estimated
by its logarithmic volume deficit. -/
theorem matrix_contraction_gap {A : Matrix ι ι ℂ}
    (hA : A.PosDef) (hA1 : A ≤ 1) :
    1 - A ≤ (-Real.log A.det.re) • (1 : Matrix ι ι ℂ) := by
  let e := hA.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (e i : ℂ)
  have hdiag : star U * A * U = diagonal d := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    exact h
  have hback : U * diagonal d * star U = A := by
    have h := hA.isHermitian.spectral_theorem.symm
    rw [conjStarAlgAut_apply] at h
    exact h
  have hU : star U * U = 1 := hA.isHermitian.eigenvectorUnitary.property.1
  have hU' : U * star U = 1 := hA.isHermitian.eigenvectorUnitary.property.2
  have he : ∀ i, 0 < e i := hA.eigenvalues_pos
  have hle : ∀ i, e i ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hA1 U
    rw [hdiag, mul_one, hU] at h
    intro i
    have h₀ := (Matrix.le_iff.mp h).diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h₀
    exact (Complex.le_def.mp (sub_nonneg.mp h₀)).1
  have hgap (i : ι) : 1 - e i ≤ -Real.log A.det.re := by
    rw [matrix_log_det_eq_sum hA, ← Finset.sum_neg_distrib]
    have hi : 1 - e i ≤ -Real.log (e i) := by
      linarith only [Real.log_le_sub_one_of_pos (he i)]
    exact hi.trans (Finset.single_le_sum
      (f := fun j ↦ -Real.log (e j))
      (fun j _ ↦ neg_nonneg.mpr (Real.log_nonpos (he j).le (hle j)))
      (Finset.mem_univ i))
  have hD : 1 - diagonal d ≤ (-Real.log A.det.re) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      Matrix.diagonal_sub, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    apply Complex.le_def.mpr
    simpa [d, Complex.smul_re, Complex.smul_im] using hgap i
  have h := star_right_conjugate_le_conjugate hD U
  rwa [mul_sub, sub_mul, mul_one, hU', hback, mul_smul_comm, mul_one, smul_mul_assoc, hU'] at h

/-- Section 3.3, the comparison at the beginning of the proof of Lemma 3.4.
Writing the larger matrix as a Gram matrix allows arbitrary noncommuting
positive Hermitian matrices and entails no uniform ellipticity assumption. -/
theorem matrix_gap_le_log_det_gap {N B : Matrix ι ι ℂ}
    (hN : N.PosDef) (hNB : N ≤ B) :
    0 ≤ B - N ∧ B - N ≤ (Real.log B.det.re - Real.log N.det.re) • B := by
  refine ⟨sub_nonneg.mpr hNB, ?_⟩
  have hB : B.PosDef := by
    simpa using hN.add_posSemidef (Matrix.le_iff.mp hNB)
  obtain ⟨V, hR⟩ := matrix_normalizing_basis hB
  let T := (↑(V⁻¹) : Matrix ι ι ℂ)
  let A := star T * N * T
  have hA : A.PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (Units.isUnit V⁻¹)).mpr hN
  have ht : (V : Matrix ι ι ℂ) * T = 1 := V.mul_inv
  have ht' : T * (V : Matrix ι ι ℂ) = 1 := V.inv_mul
  have hn : star (V : Matrix ι ι ℂ) * A * V = N := by
    unfold A
    rw [← mul_assoc, ← mul_assoc, ← star_mul, ht', star_one, one_mul, mul_assoc, ht', mul_one]
  have hA1 : A ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hNB T
    rw [hR, ← mul_assoc, ← star_mul, ht, star_one, one_mul, ht] at h
    exact h
  have hlog : Real.log B.det.re - Real.log N.det.re = - Real.log A.det.re := by
    have h := matrix_log_det_congruence hA V.isUnit
    rw [hn] at h
    have h' := matrix_log_det_congruence Matrix.PosDef.one V.isUnit
    rw [mul_one, ← hR, det_one, Complex.one_re, Real.log_one] at h'
    linarith only [h, h']
  rw [hlog]
  have h := star_left_conjugate_le_conjugate (matrix_contraction_gap hA hA1)
    (V : Matrix ι ι ℂ)
  rwa [mul_sub, sub_mul, mul_one, hn, ← hR, mul_smul_comm, mul_one, smul_mul_assoc, ← hR] at h

/-- Passage to an absolute bound via an upper bound on B. -/
theorem matrix_gap_le_smul {N B : Matrix ι ι ℂ} {δ L : ℝ} (hN : N.PosDef) (hNB : N ≤ B)
    (hδ : 0 ≤ δ) (hlog : Real.log B.det.re - Real.log N.det.re ≤ δ)
    (hL : B ≤ L • (1 : Matrix ι ι ℂ)) :
    0 ≤ B - N ∧ B - N ≤ δ • B ∧ δ • B ≤ (δ * L) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨h₀, h₁⟩ := matrix_gap_le_log_det_gap hN hNB
  refine ⟨h₀, h₁.trans (smul_le_smul_of_nonneg_right hlog
    (hN.posSemidef.nonneg.trans hNB)), ?_⟩
  rw [mul_smul]
  exact smul_le_smul_of_nonneg_left hL hδ

section Average

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {A : α → Matrix ι ι ℂ}

/-- Strict positivity of the average, with no uniform lower bound required. -/
theorem matrix_average_posDef (hA : ∀ᵐ x ∂μ, (A x).PosDef) (hi : Integrable A μ) :
    (∫ x, A x ∂μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · change (starL' ℝ) (∫ x, A x ∂μ) = ∫ x, A x ∂μ
    rw [← ContinuousLinearEquiv.integral_comp_comm]
    exact integral_congr_ae (hA.mono fun x hx ↦ hx.isHermitian.eq)
  intro v hv
  let q : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [smul_mulVec, dotProduct_smul]; rfl }
  let Q := LinearMap.toContinuousLinearMap q
  let f := fun x ↦ (Q (A x)).re
  have hp : ∀ᵐ x ∂μ, 0 < Q (A x) := hA.mono fun x hx ↦ hx.dotProduct_mulVec_pos hv
  have hr : ∀ᵐ x ∂μ, 0 < f x := hp.mono fun _ hx ↦ (Complex.pos_iff.mp hx).1
  have hQ := Q.integrable_comp hi
  change 0 < Q (∫ x, A x ∂μ)
  rw [← Q.integral_comp_comm hi, Complex.pos_iff]
  constructor
  · change 0 < Complex.reCLM (∫ x, Q (A x) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hQ]
    have hs : Function.support f =ᵐ[μ] Set.univ := by
      filter_upwards [hr] with x hx
      exact iff_of_true hx.ne' (Set.mem_univ x)
    have hn : 0 ≤ᵐ[μ] f := hr.mono fun _ hx ↦ hx.le
    change 0 < ∫ x, f x ∂μ
    rw [integral_pos_iff_support_of_nonneg_ae hn (Complex.reCLM.integrable_comp hQ),
      measure_congr hs, measure_univ]
    exact zero_lt_one
  · change 0 = Complex.imCLM (∫ x, Q (A x) ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hQ]
    exact (integral_eq_zero_of_ae (hp.mono fun _ hx ↦ (Complex.pos_iff.mp hx).2.symm)).symm

/-- Jensen inequality used for the determinant deficit in Lemma 3.3.
Integration of the supporting affine functional eliminates its linear term. -/
theorem matrix_log_det_average (hA : ∀ᵐ x ∂μ, (A x).PosDef) (hi : Integrable A μ)
    (hl : Integrable (fun x ↦ Real.log (A x).det.re) μ) :
    (∫ x, Real.log (A x).det.re ∂μ) ≤ Real.log (∫ x, A x ∂μ).det.re := by
  let B := ∫ x, A x ∂μ
  have hB : B.PosDef := matrix_average_posDef hA hi
  let L := Complex.reCLM.comp (LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap ι ℝ ℂ).comp (LinearMap.mulLeft ℝ B⁻¹)))
  have h : (fun x ↦ Real.log (A x).det.re - Real.log B.det.re) ≤ᵐ[μ]
      (fun x ↦ L (A x - B)) := hA.mono fun _ hx ↦ matrix_log_det_support hx hB
  have h₁ : Integrable (fun x ↦ Real.log (A x).det.re - Real.log B.det.re) μ :=
    hl.sub (integrable_const _)
  have h₂ : Integrable (fun x ↦ A x - B) μ := hi.sub (integrable_const _)
  have hm := integral_mono_ae h₁ (L.integrable_comp h₂) h
  rw [integral_sub hl (integrable_const _),
    L.integral_comp_comm h₂, integral_sub hi (integrable_const B),
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at hm
  change (∫ x, Real.log (A x).det.re ∂μ) - Real.log B.det.re ≤ L (B - B) at hm
  rw [sub_self, map_zero] at hm
  exact sub_nonpos.mp hm

/-- In particular no integrability hypotheses need to be supplied separately
for the paper's continuous positive matrix family on a compact interval. -/
theorem matrix_log_det_average_continuous [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (hA : ∀ x, (A x).PosDef) (hc : Continuous A) :
    (∫ x, Real.log (A x).det.re ∂μ) ≤ Real.log (∫ x, A x ∂μ).det.re := by
  have hl : Continuous (fun x ↦ Real.log (A x).det.re) :=
    (Complex.continuous_re.comp hc.matrix_det).log
      (fun x ↦ (Complex.pos_iff.mp (hA x).det_pos).1.ne')
  exact matrix_log_det_average (ae_of_all μ hA)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hl.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The first determinant inequality of Lemma 3.3, with `T = U (I + V)`.
An operator norm bound strictly below 1 gives invertibility. Unitarity of U
cancels its determinant in the volume ratio. -/
theorem matrix_log_det_pullback_average [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {U V : α → Matrix ι ι ℂ} (hA : ∀ x, (A x).PosDef)
    (hU : ∀ x, star (U x) * U x = 1) (hV : ∀ x, ‖V x‖ < 1)
    (cA : Continuous A) (cU : Continuous U) (cV : Continuous V) :
    (∫ x, Real.log (A x).det.re ∂μ) + 2 * (∫ x, Real.log ‖(1 + V x).det‖ ∂μ) ≤
      Real.log (∫ x, star (U x * (1 + V x)) * A x * (U x * (1 + V x)) ∂μ).det.re := by
  let G := fun x ↦ 1 + V x
  let T := fun x ↦ U x * G x
  let P := fun x ↦ star (T x) * A x * T x
  have hG (x : α) : IsUnit (G x) := by
    simpa [G] using isUnit_one_sub_of_norm_lt_one (x := -V x) (by simpa using hV x)
  have hu (x : α) : IsUnit (U x) :=
    isUnit_of_mul_isUnit_right (show IsUnit (star (U x) * U x) by rw [hU x]; exact isUnit_one)
  have hP (x : α) : (P x).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff ((hu x).mul (hG x))).mpr (hA x)
  have cG : Continuous G := continuous_const.add cV
  have cT : Continuous T := cU.mul cG
  have cP : Continuous P := (cT.star.mul cA).mul cT
  have hlog (x : α) : Real.log (P x).det.re =
      Real.log (A x).det.re + 2 * Real.log ‖(G x).det‖ := by
    have hdet : (star (U x) * A x * U x).det = (A x).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (star (U x)).det, mul_assoc,
        ← Matrix.det_mul, hU, det_one, mul_one]
    have hx := matrix_log_det_congruence
      ((Matrix.IsUnit.posDef_star_left_conjugate_iff (hu x)).mpr (hA x)) (hG x)
    rw [hdet] at hx
    simpa only [P, T, star_mul, mul_assoc] using hx
  have hlA : Continuous (fun x ↦ Real.log (A x).det.re) :=
    (Complex.continuous_re.comp cA.matrix_det).log
      (fun x ↦ (Complex.pos_iff.mp (hA x).det_pos).1.ne')
  have hlG : Continuous (fun x ↦ 2 * Real.log ‖(G x).det‖) :=
    continuous_const.mul (cG.matrix_det.norm.log fun x ↦ norm_ne_zero_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp (hG x)).ne_zero)
  have h := matrix_log_det_average_continuous μ hP cP
  simp_rw [hlog] at h
  rw [integral_add (hlA.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hlG.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul] at h
  exact h

end Average

end MAKH
