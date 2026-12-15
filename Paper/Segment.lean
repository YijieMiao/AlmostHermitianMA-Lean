module

public import DiniEndpoint.ABTheorems

/-! The symbol in (7.1) and the pointwise integral identities of §§7.1, 8.4. -/
@[expose] public section

noncomputable section
open Matrix Set MAKH.Frozen Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MAKH.AB.Section71

set_option maxHeartbeats 900000
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {κ : ℝ} {A B : Matrix ι ι ℂ}

theorem root_congruence (hκ : 0 < κ) (ha : A ∈ window ι κ)
    {R : Matrix ι ι ℂ} (hr : R.PosSemidef) :
    κ • R ≤ CFC.sqrt R * A⁻¹ * CFC.sqrt R ∧
      CFC.sqrt R * A⁻¹ * CFC.sqrt R ≤ κ⁻¹ • R ∧
      (CFC.sqrt R * A⁻¹ * CFC.sqrt R).trace = (A⁻¹ * R).trace := by
  obtain ⟨_,hl,hu,_⟩ := inverse_bounds hκ ha
  have hs : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have h (X Y : Matrix ι ι ℂ) (hxy : X ≤ Y) :
      CFC.sqrt R * X * CFC.sqrt R ≤ CFC.sqrt R * Y * CFC.sqrt R := by
    have hp := (Matrix.le_iff.mp hxy).mul_mul_conjTranspose_same (CFC.sqrt R)
    rw [hs,Matrix.mul_sub,Matrix.sub_mul] at hp
    exact Matrix.le_iff.mpr hp
  refine ⟨?_,?_,?_⟩
  · simpa only [Matrix.mul_smul,Matrix.mul_one,smul_mul_assoc,
      CFC.sqrt_mul_sqrt_self _ hr.nonneg] using h _ _ hl
  · simpa only [Matrix.mul_smul,Matrix.mul_one,smul_mul_assoc,
      CFC.sqrt_mul_sqrt_self _ hr.nonneg] using h _ _ hu
  · rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hr.nonneg, Matrix.trace_mul_comm]

/-- The real coordinates are orthonormal, so the concatenated frame
has Gram matrix one. The covector entries are real. -/
theorem principal_symbol (hκ : 0 < κ) (ha : A ∈ window ι κ)
    (W : Matrix d ι ℂ) (hw : gram W = 1) (ξ : d → ℝ) :
    let R := project W (vecMulVec ξ ξ)
    R.PosSemidef ∧ R.trace.re = (∑ i, ξ i ^ 2) / 2 ∧
    κ / 2 * (∑ i, ξ i ^ 2) ≤ (A⁻¹ * R).trace.re ∧
    (A⁻¹ * R).trace.re ≤ 1 / (2*κ) * (∑ i, ξ i ^ 2) := by
  intro R
  have hξ : (vecMulVec ξ ξ).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star ξ
  have hr : R.PosSemidef := project_nonneg W hξ
  have ht : R.trace.re = (∑ i, ξ i ^ 2) / 2 := by
    rw [show R = _ from rfl, project_trace, hw, Matrix.one_mul, Matrix.trace_vecMulVec]
    simp [dotProduct, sq]
  have hp := slope_bounds hκ ha hr
  rw [ht] at hp
  refine ⟨hr,ht,?_,?_⟩
  · exact le_trans (by ring_nf; exact le_rfl) hp.1
  · exact hp.2.trans_eq (by ring)

def segment (A B : Matrix ι ι ℂ) (t : ℝ) := A + t • (B-A)

theorem segment_window (ha : A ∈ window ι κ) (hb : B ∈ window ι κ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : segment A B t ∈ window ι κ := by
  have h : Convex ℝ (window ι κ) := convex_Icc _ _
  have hh := h ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [sub_smul,one_smul] at hh
  rw [segment,smul_sub,← add_sub_assoc,add_sub_right_comm]
  exact hh

theorem integral_ready (hκ : 0 < κ) (ha : A ∈ window ι κ) (hb : B ∈ window ι κ)
    (R : Matrix ι ι ℂ) :
    IntervalIntegrable (fun t => ((segment A B t)⁻¹ * R).trace.re)
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro t ht
  have hp := (inverse_bounds hκ (segment_window ha hb ht)).1.det_pos
  have hinv : ContinuousAt (fun X : Matrix ι ι ℂ => X⁻¹) (segment A B t) := by
    apply continuousAt_matrix_inv
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hp.ne'
  have hs : Continuous (segment A B) := by unfold segment; fun_prop
  have htr : Continuous (fun X : Matrix ι ι ℂ => X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (htr.continuousAt.comp ((hinv.comp hs.continuousAt).fun_mul
    continuousAt_const)).continuousWithinAt

theorem log_segment (hκ : 0 < κ) (ha : A ∈ window ι κ) (hb : B ∈ window ι κ) :
    (∫ t in (0:ℝ)..1, ((segment A B t)⁻¹ * (B-A)).trace.re) =
      Real.log B.det.re - Real.log A.det.re := by
  let f (t : ℝ) := Real.log (segment A B t).det.re
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f ((segment A B t)⁻¹ * (B-A)).trace.re t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hba := (inverse_bounds hκ hb).1.isHermitian.sub
      (inverse_bounds hκ ha).1.isHermitian
    have h := log_line_deriv (inverse_bounds hκ (segment_window ha hb ht)).1 hba
    have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
      HasDerivAt (fun s : ℝ => Real.log (segment A B t + s • (B-A)).det.re)
        ((segment A B t)⁻¹ * (B-A)).trace.re (t-t))
    apply h'.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by
      simp only [f,segment,sub_smul,add_assoc,add_sub_cancel]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integral_ready hκ ha hb (B-A))
  simpa [f,segment] using he

theorem averaged_symbol (hκ : 0 < κ) (ha : A ∈ window ι κ) (hb : B ∈ window ι κ)
    (W : Matrix d ι ℂ) (hw : gram W = 1) (ξ : d → ℝ) :
    let R := project W (vecMulVec ξ ξ)
    let σ := ∫ t in (0:ℝ)..1, ((segment A B t)⁻¹ * R).trace.re
    κ / 2 * (∑ i, ξ i ^ 2) ≤ σ ∧ σ ≤ 1 / (2*κ) * (∑ i, ξ i ^ 2) := by
  intro R σ
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    (principal_symbol hκ (segment_window ha hb ht) W hw ξ).2.2
  have hi := integral_ready hκ ha hb R
  constructor
  · simpa [σ] using intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const hi (fun t ht => (hp t ht).1)
  · simpa [σ] using intervalIntegral.integral_mono_on zero_le_one
      hi intervalIntegrable_const (fun t ht => (hp t ht).2)

end MAKH.AB.Section71
