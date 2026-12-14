module

public import MAKH.FrozenMatrix

@[expose] public section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι]

/-- MA L1753–1756. In a real chart W has columns e_j − i J e_j. -/
noncomputable def project (W : Matrix d ι ℂ) :
    Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun N => (1/2 : ℝ) • (Wᴴ * (N.map Complex.ofReal) * W)
      map_add' := by
        intro N M
        rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := by
        intro r N
        have he : (r • N).map Complex.ofReal = r • N.map Complex.ofReal := by
          ext i j
          simp [Complex.real_smul]
        rw [he, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
        rfl }

/-- The real frame Gram matrix, equal to XXᵀ + YYᵀ when W = X − iY. -/
def gram (W : Matrix d ι ℂ) : Matrix d d ℝ :=
  (W * Wᴴ).map Complex.re

omit [Fintype ι] in
private theorem project_apply (W : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    project W N = (1/2 : ℝ) • (Wᴴ * (N.map Complex.ofReal) * W) := rfl

omit [Fintype ι] in
theorem project_hermitian (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.IsSymm) :
    (project W N).IsHermitian := by
  have h : (N.map Complex.ofReal)ᴴ = N.map Complex.ofReal := by
    ext i j
    simp [hN.apply]
  rw [project_apply]
  apply Matrix.IsHermitian.smul _ (show IsSelfAdjoint (1/2:ℝ) by simp [IsSelfAdjoint])
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem complex_nonneg [DecidableEq d] {N : Matrix d d ℝ} (hN : N.PosSemidef) :
    (N.map Complex.ofReal).PosSemidef := by
    obtain ⟨R,hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
    have he : (N.map Complex.ofReal) = (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal := by
      rw [hr, Matrix.star_eq_conjTranspose]
      ext i j
      simp [Matrix.mul_apply]
    rw [he]
    exact posSemidef_conjTranspose_mul_self _

omit [Fintype ι] in
theorem project_nonneg (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.PosSemidef) :
    (project W N).PosSemidef := by
  classical
  have hn := complex_nonneg hN
  rw [project_apply]
  exact (hn.conjTranspose_mul_mul_same W).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem project_trace (W : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    (project W N).trace.re = (gram W * N).trace / 2 := by
  rw [project_apply, trace_smul, Complex.smul_re, smul_eq_mul, trace_mul_cycle]
  have he : (W * Wᴴ * N.map Complex.ofReal).trace.re = (gram W * N).trace := by
    simp [Matrix.trace, gram, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  rw [he]
  ring

theorem project_quadratic (W : Matrix d ι ℂ) (N : Matrix d d ℝ) (v : ι → ℂ) :
    let X := fun j => ((W *ᵥ v) j).re
    let Y := fun j => ((W *ᵥ v) j).im
    (star v ⬝ᵥ project W N *ᵥ v).re = (X ⬝ᵥ N *ᵥ X + Y ⬝ᵥ N *ᵥ Y) / 2 := by
  dsimp only
  rw [project_apply, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.im_sum,
    Complex.mul_im, Matrix.map_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  ring

/-- In real frame coordinates, multiplication of v by i is the almost complex
structure. This form of the quadratic identity uses only real tangent vectors. -/
theorem project_frame_identity (W : Matrix d ι ℂ) (N : Matrix d d ℝ) (v : ι → ℂ) :
    let X := fun z j => ((W *ᵥ z) j).re
    (star v ⬝ᵥ project W N *ᵥ v).re =
      (X v ⬝ᵥ N *ᵥ X v + X (Complex.I • v) ⬝ᵥ N *ᵥ X (Complex.I • v)) / 2 := by
  let Y := fun j => ((W *ᵥ v) j).im
  have h : (fun j => ((W *ᵥ (Complex.I • v)) j).re) = -Y := by
    ext i
    simp [Matrix.mulVec_smul, Complex.mul_re, Y]
  dsimp only
  rw [project_quadratic, h, Matrix.mulVec_neg, neg_dotProduct_neg]

/-- The real frame matrix with columns e_j and J e_j. -/
def frame (W : Matrix d ι ℂ) : Matrix d (ι ⊕ ι) ℝ :=
  Matrix.of (fun i => Sum.elim (fun j => (W i j).re) (fun j => -(W i j).im))

omit [Fintype d] in
theorem gram_frame (W : Matrix d ι ℂ) : gram W = frame W * (frame W)ᴴ := by
  ext i j
  simp [frame, gram, Function.swap, Matrix.mul_apply, Fintype.sum_sum_type, Complex.re_sum,
    Complex.mul_re, Finset.sum_add_distrib]

variable [DecidableEq d]

/-- The Gram spectrum is bounded below by the determinant/trace estimate
already proved in MA Remark 3.5. No ellipticity of the projection is assumed. -/
theorem gram_window {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ W : Matrix d ι ℂ,
      Function.Injective (fun v => v ᵥ* frame W) →
      c ≤ (gram W).det → (gram W).trace ≤ T →
      (gram W).map Complex.ofReal ∈ window d η := by
  obtain ⟨η,hη,hη',h⟩ := uniform_ellipticity (ι := d) hc hT
  refine ⟨η,hη,hη',?_⟩
  intro W hinj hd ht
  have hG : (gram W).PosDef := by
    rw [gram_frame]
    exact Matrix.PosDef.mul_conjTranspose_self _ hinj
  have hP := (complex_nonneg hG.posSemidef).posDef_iff_isUnit.mpr
    (hG.isUnit.map Complex.ofRealHom.mapMatrix)
  apply h _ hP
  · have he : ((gram W).map Complex.ofReal).det = ((gram W).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom _).symm
    rw [he, Complex.ofReal_re]
    exact hd
  · simpa [Matrix.trace, Complex.re_sum] using ht

theorem project_trace_bounds {η : ℝ} {W : Matrix d ι ℂ}
    (hw : (gram W).map Complex.ofReal ∈ window d η) {N : Matrix d d ℝ}
    (hN : N.PosSemidef) :
    η / 2 * N.trace ≤ (project W N).trace.re ∧
      (project W N).trace.re ≤ η⁻¹ / 2 * N.trace := by
  have h₁ := trace_mono hw.1 (complex_nonneg hN)
  have h₂ := trace_mono hw.2 (complex_nonneg hN)
  have he (A B : Matrix d d ℝ) :
      (A.map Complex.ofReal * B.map Complex.ofReal).trace.re = (A * B).trace := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  have htr : (N.map Complex.ofReal).trace.re = N.trace := by simp [Matrix.trace, Complex.re_sum]
  rw [smul_mul_assoc, one_mul, trace_smul, Complex.smul_re, smul_eq_mul, htr, he] at h₁
  rw [smul_mul_assoc, one_mul, trace_smul, Complex.smul_re, smul_eq_mul, htr, he] at h₂
  rw [project_trace]
  constructor <;> linarith only [h₁,h₂]

/-- Uniform frame constants on a compact chart follow from continuity and
linear independence. The constants are chosen before the centre and test matrix. -/
theorem compact_frame_window {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (hne : S.Nonempty) (W : X → Matrix d ι ℂ) (hw : ContinuousOn W S)
    (hi : ∀ x ∈ S, Function.Injective (fun v => v ᵥ* frame (W x))) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ x ∈ S,
      (gram (W x)).map Complex.ofReal ∈ window d η := by
  have hgram : Continuous (gram : Matrix d ι ℂ → Matrix d d ℝ) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_map Complex.continuous_re
  obtain ⟨a,ha,hmin⟩ := hs.exists_isMinOn hne (hgram.matrix_det.comp_continuousOn hw)
  obtain ⟨b,_,hmax⟩ := hs.exists_isMaxOn hne (hgram.matrix_trace.comp_continuousOn hw)
  have hp : 0 < (gram (W a)).det := by
    rw [gram_frame]
    exact (Matrix.PosDef.mul_conjTranspose_self _ (hi a ha)).det_pos
  have ht : 0 < max 1 (gram (W b)).trace := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨η,hη,hη',h⟩ := gram_window (d := d) (ι := ι) hp ht
  exact ⟨η,hη,hη',fun x hx => h _ (hi x hx) (hmin hx) ((hmax hx).trans (le_max_right _ _))⟩

end MAKH.Frozen
