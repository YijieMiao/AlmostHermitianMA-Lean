module

public import MAKH.ViscDensity
public import MAKH.ViscTests

@[expose] public section

/-!
# Matrix tests for continuous viscosity solutions (MA §4.4)

For each test the pointwise determinant comparisons are equivalent to the
exterior equations in every adapted frame. The reference density is
positive, even though the lower test can be singular or outside the cone.
-/

noncomputable section

open Bundle Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder

namespace MAKH.AH

open MAKH.Intrinsic MAKH.Strong MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- The full test form in the chosen coordinates. -/
def testMatrix (J : EndField E M) (ωg : TwoField E M) (p : M) (z : E) (q : E → ℝ)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Matrix (Fin n) (Fin n) ℂ :=
  frameMatrix (inFrame J p z) (localForm (inFrame J p) (inFrameForm ωg p) q z) T e

/-- The reference form in the same coordinates as the test. -/
def referenceMatrix (J : EndField E M) (χ : TwoField E M) (p : M) (z : E)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Matrix (Fin n) (Fin n) ℂ :=
  frameMatrix (inFrame J p z) (inFrameForm χ p z) T e

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem inFrameForm_positive (hχ : IsPositiveForm J χ) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (X : E) (hX : X ≠ 0) :
    0 < inFrameForm χ p z X (inFrame J p z X) := by
  change 0 < χ _ (chartTangent p z X) (chartTangent p z (inFrame J p z X))
  rw [frame_intertwines J p hz]
  exact hχ.2.2.2 _ _ (fun he ↦ hX ((chartTangent_invertible p hz).injective
    (he.trans (map_zero _).symm)))

section Frame

variable (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
  (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target)
  (q : E → ℝ) (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
  (hb : ∀ i, e (.inr i) = frameJ T (inFrame J p z) (e (.inl i)))

include hJ hw hz hb in
theorem testCone_iff_posSemidef :
    testCone J ωg p z q ↔ (testMatrix J ωg p z q T e).PosSemidef :=
  (visc_frameMatrix_posSemidef_iff _ (frame_square hJ p hz)
    (localForm (inFrame J p) (inFrameForm ωg p) q z) (localForm_skew (form_skew hw p z))
    (localForm_type (frame_square hJ p hz) (form_type hw p hz)) T e hb).symm

include hJ hχ hz hb in
theorem referenceMatrix_posDef :
    (referenceMatrix J χ p z T e).PosDef :=
  frameMatrix_posDef _ (frame_square hJ p hz) _ (form_skew hχ p z) (form_type hχ p hz)
    T e hb (inFrameForm_positive hχ p hz)

include hJ hw hz in
theorem testMatrix_hermitian :
    (testMatrix J ωg p z q T e).IsHermitian :=
  frameMatrix_hermitian _ (frame_square hJ p hz)
    (localForm (inFrame J p) (inFrameForm ωg p) q z) (localForm_skew (form_skew hw p z))
    (localForm_type (frame_square hJ p hz) (form_type hw p hz)) T e

variable [FiniteDimensional ℝ E]

include hJ hz hb in
theorem testDensity_det_iff (r : ℝ) :
    testDensity n hw hχ p z q r ↔
      (testMatrix J ωg p z q T e).det = (r : ℂ) * (referenceMatrix J χ p z T e).det :=
  visc_realWedge_equation _ (frame_square hJ p hz)
    (localForm (inFrame J p) (inFrameForm ωg p) q z) (localForm_skew (form_skew hw p z))
    (localForm_type (frame_square hJ p hz) (form_type hw p hz))
    T e hb _ (form_skew hχ p z) (form_type hχ p hz) r

include hJ hz hb in
theorem testDensity_ratio_iff (r : ℝ) :
    testDensity n hw hχ p z q r ↔
      (testMatrix J ωg p z q T e).det.re / (referenceMatrix J χ p z T e).det.re = r := by
  have hpos := (referenceMatrix_posDef hJ hχ p hz T e hb).det_pos
  have hA := testMatrix_hermitian hJ hw p hz q T e
  have hstar : star (testMatrix J ωg p z q T e).det = (testMatrix J ωg p z q T e).det := by
    rw [← Matrix.det_conjTranspose, hA.eq]
  have him : (testMatrix J ωg p z q T e).det.im = 0 := by
    have h := congrArg Complex.im hstar
    rw [Complex.star_def, Complex.conj_im] at h
    linarith only [h]
  rw [testDensity_det_iff hJ hw hχ p hz q T e hb, div_eq_iff (Complex.pos_iff.mp hpos).1.ne',
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    him, ← (Complex.pos_iff.mp hpos).2]
  simp

include hJ hz hb in
theorem upper_test_det_iff (a : ℝ) :
    (∃ r, testDensity n hw hχ p z q r ∧ a ≤ r) ↔
      a * (referenceMatrix J χ p z T e).det.re ≤ (testMatrix J ωg p z q T e).det.re := by
  have hpos := (referenceMatrix_posDef hJ hχ p hz T e hb).det_pos
  simp_rw [testDensity_ratio_iff hJ hw hχ p hz q T e hb]
  simp only [exists_eq_left', le_div_iff₀ (Complex.pos_iff.mp hpos).1]

include hJ hz hb in
theorem lower_test_det_iff (a : ℝ) :
    (∃ r, testDensity n hw hχ p z q r ∧ r ≤ a) ↔
      (testMatrix J ωg p z q T e).det.re ≤ a * (referenceMatrix J χ p z T e).det.re := by
  have hpos := (referenceMatrix_posDef hJ hχ p hz T e hb).det_pos
  simp_rw [testDensity_ratio_iff hJ hw hχ p hz q T e hb]
  simp only [exists_eq_left', div_le_iff₀ (Complex.pos_iff.mp hpos).1]

include hJ hz hb in
/-- Strict positivity is a consequence of an upper test with positive density. -/
theorem upper_test_posDef {a : ℝ} (ha : 0 < a) (hcone : testCone J ωg p z q)
    (hd : ∃ r, testDensity n hw hχ p z q r ∧ a ≤ r) :
    (testMatrix J ωg p z q T e).PosDef := by
  have hp := (testCone_iff_posSemidef hJ hw p hz q T e hb).mp hcone
  have hχp := (Complex.pos_iff.mp (referenceMatrix_posDef hJ hχ p hz T e hb).det_pos).1
  have he := (upper_test_det_iff hJ hw hχ p hz q T e hb a).mp hd
  have hne := (mul_pos ha hχp).trans_le he
  apply hp.posDef_iff_det_ne_zero.mpr
  exact fun h ↦ hne.ne' (congrArg Complex.re h)

end Frame

/-- Matrix convention for normalized continuous viscosity solutions.
The quantification is over every adapted frame. No metric normalization
is imposed. A lower test outside the closed positive cone is unrestricted. -/
def matrixViscosity (n : ℕ) (J : EndField E M) (ωg χ : TwoField E M)
    (v F : M → ℝ) (c : ℝ) : Prop :=
  Continuous v ∧ sSup (range v) = 0 ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt 𝓘(ℝ,E) p).target →
    ∀ (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E),
      (∀ i, e (.inr i) = frameJ T (inFrame J p z) (e (.inl i))) →
    ∀ q : E → ℝ, ContDiffAt ℝ 2 q z →
      (IsLocalMax (localPotential E v p - q) z →
        (testMatrix J ωg p z q T e).PosSemidef ∧
          Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c) *
            (referenceMatrix J χ p z T e).det.re ≤ (testMatrix J ωg p z q T e).det.re) ∧
      (IsLocalMin (localPotential E v p - q) z →
        (testMatrix J ωg p z q T e).PosSemidef →
          (testMatrix J ωg p z q T e).det.re ≤ Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c) *
            (referenceMatrix J χ p z T e).det.re)

variable [FiniteDimensional ℝ E]

/-- Both tests, with the same arbitrary additive normalization and chart
quantifiers. The dimension hypothesis constructs an adapted frame for
the reverse implication, preventing vacuity. -/
theorem viscosity_iff_matrix (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (v F : M → ℝ) (c : ℝ) :
    viscosity n hw hχ v F c ↔ matrixViscosity n J ωg χ v F c := by
  constructor
  · rintro ⟨hv,hs,h⟩
    refine ⟨hv, hs, ?_⟩
    intro p z hz T e hb q hq
    have hh := h p z hz q hq
    rw [testCone_iff_posSemidef hJ hw p hz q T e hb,
      upper_test_det_iff hJ hw hχ p hz q T e hb, lower_test_det_iff hJ hw hχ p hz q T e hb] at hh
    exact hh
  · rintro ⟨hv,hs,h⟩
    refine ⟨hv, hs, ?_⟩
    intro p z hz q hq
    have hj := frame_square hJ p hz
    obtain ⟨T,hT⟩ := exists_metric_frame _ hj _ (form_skew hχ p z)
      (form_type hχ p hz) (inFrameForm_positive hχ p hz)
    have ho := frameJ_orthogonal _ hj _ (form_skew hχ p z) T hT
    obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T) ho hd
    rw [testCone_iff_posSemidef hJ hw p hz q T e hb,
      upper_test_det_iff hJ hw hχ p hz q T e hb, lower_test_det_iff hJ hw hχ p hz q T e hb]
    exact h p z hz T e hb q hq

end MAKH.AH
