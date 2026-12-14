module

public import MAKH.PairedChoice
public import MAKH.Normalization
public import MAKH.MatrixRemainder

@[expose] public section

/-!
# From the geometric comparison to the horizontal bound

MA §§3.2–3.3. Nonnegativity of the actual second variations implies
Loewner order from the comparison on unit real vectors. The relative
determinant estimate then controls the horizontal second variation.
-/

noncomputable section

open Set MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MAKH.Paired

open Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : ℝ → E} {ρ B m p q r L A C ε : ℝ} {u w : E → ℝ}
  {F : E × E → E} {ψ : ℝ → ℝ} {J : E →L[ℝ] E}
  {d : E →L[ℝ] E →L[ℝ] E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The paired second variation in the chosen directions. -/
def pairedQ (B r p q L : ℝ) (u w : E → ℝ) (F : E × E → E)
    (h : ℝ → E) (J : E →L[ℝ] E) (d : E →L[ℝ] E →L[ℝ] E) (X : E) : ℝ :=
  let Y := chosen J d (fderiv ℝ w 0) p h
  Q B r p q L u w (u ∘ F) h X (Y X) + Q B r p q L u w (u ∘ F) h (J X) (Y (J X))

theorem pairedQ_nonneg (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h) (J : E →L[ℝ] E)
    (d : E →L[ℝ] E →L[ℝ] E) (X : E) :
    0 ≤ pairedQ B r p q L u w F h J d X := by
  have hq (Y : E) : 0 ≤ Q B r p q L u w (u ∘ F) h Y (chosen J d (fderiv ℝ w 0) p h Y) :=
    Q_nonneg hd hmax Y
      (((Transport.H J d (fderiv ℝ w 0) p).flip Y).continuous.comp_continuousOn hd.2.1)
      (Transport.variations_mean J d (fderiv ℝ w 0) p (law_int hd.2.1) hd.2.2.2.1 Y).2
  exact add_nonneg (hq X) (hq (J X))

/-- Real evaluation of a Hermitian matrix in the chosen complex coframe. -/
def matVal (A : Matrix ι ι ℂ) (x : ι → ℂ) := (star x ⬝ᵥ A *ᵥ x).re

omit [CompleteSpace E] [DecidableEq ι] in
theorem order_of_unit {N M : Matrix ι ι ℂ} (hN : N.IsHermitian) (hM : M.IsHermitian)
    (f : E ≃ₗ[ℝ] (ι → ℂ))
    (h : ∀ X : E, ‖X‖ = 1 → matVal N (f X) ≤ matVal M (f X)) :
    N ≤ M := by
  refine matrix_order_of_quadratic hN hM ?_
  intro v
  obtain ⟨X,rfl⟩ := f.surjective v
  by_cases hx : X = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  let Y := ‖X‖⁻¹ • X
  have hy : ‖Y‖ = 1 := norm_smul_inv_norm hx
  have he : f X = ‖X‖ • f Y := by rw [← map_smul]; simp [Y,smul_smul,hn.ne']
  rw [he,star_smul,star_trivial,mulVec_smul,mulVec_smul,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,Complex.smul_re,Complex.smul_re,Complex.smul_re,
    Complex.smul_re,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h Y hy) hn.le) hn.le

omit [DecidableEq ι] in
theorem matVal_mono {N M : Matrix ι ι ℂ} (h : N ≤ M) (v : ι → ℂ) :
    matVal N v ≤ matVal M v := by
  have he := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp h)).2 v)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

/-- The measured Loewner deficit controls the horizontal form (MA §3.3).
No spectral lower bound on the larger matrix enters. -/
theorem horizontal_of_logdet (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h)
    {N M : Matrix ι ι ℂ} (hN : N.PosDef) (hM : M.PosDef)
    (f : E ≃ₗ[ℝ] (ι → ℂ)) (hunit : ∀ X : E, ‖X‖ = 1 → matVal 1 (f X) = 1)
    (hcmp : ∀ X : E, ‖X‖ = 1 → pairedQ B r p q L u w F h J d X ≤
      2*(matVal M (f X) - matVal N (f X)))
    (hA : 0 ≤ A) (hlog : Real.log M.det.re - Real.log N.det.re ≤ A*ε^2)
    (hop : M ≤ (C*L) • (1 : Matrix ι ι ℂ)) :
    N ≤ M ∧ Horizontal B r p q L (2*A*C) ε u w F h J d := by
  have hn : N ≤ M := by
    apply order_of_unit hN.isHermitian hM.isHermitian f
    intro X hx
    have h0 := (pairedQ_nonneg hd hmax J d X).trans (hcmp X hx)
    linarith only [h0]
  obtain ⟨_,hb,hc⟩ := matrix_gap_le_smul hN hn (by positivity) hlog hop
  refine ⟨hn,?_⟩
  intro X hx
  refine (hcmp X hx).trans ?_
  have hle := matVal_mono (hb.trans hc) (f X)
  have he := hunit X hx
  unfold matVal at hle he ⊢
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re,smul_mulVec,dotProduct_smul,
    Complex.smul_re,smul_eq_mul,he,mul_one] at hle
  exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans (le_of_eq (by ring))


variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- Hermitian pullback comparison plus the logarithmic density modulus
imply the horizontal estimate. α can be the compact parameter interval.
The scalar size condition explicitly tracks dimension, scaling and
the norm of the linear correction. -/
theorem horizontal_of_pullback (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h)
    {M : Matrix ι ι ℂ} {Y U V : α → Matrix ι ι ℂ} {s R ω : ℝ}
    (hM : M.PosDef) (hs : 0 < s)
    (hY : ∀ z, (Y z).PosDef) (hU : ∀ z, star (U z) * U z = 1)
    (cY : Continuous Y) (cU : Continuous U) (cV : Continuous V)
    (hmean : (∫ z, V z ∂μ) = 0) (hV : ∀ z, ‖V z‖ ≤ R) (hR : R ≤ 1/2)
    (hmod : ∀ z, Real.log M.det.re - Real.log (Y z).det.re ≤ ω)
    (hA : 0 ≤ A)
    (hsize : Fintype.card ι * (s-1) + ω + 8*Fintype.card ι*R^2 ≤ A*ε^2)
    (hop : s • M ≤ (C*L) • (1 : Matrix ι ι ℂ))
    (f : E ≃ₗ[ℝ] (ι → ℂ)) (hunit : ∀ X : E, ‖X‖ = 1 → matVal 1 (f X) = 1) :
    let T := fun z => U z * (1+V z)
    let N := ∫ z, star (T z) * Y z * T z ∂μ
    (∀ X : E, ‖X‖ = 1 → pairedQ B r p q L u w F h J d X ≤
      2*(matVal (s • M) (f X) - matVal N (f X))) →
    N.PosDef ∧ N ≤ s • M ∧ Horizontal B r p q L (2*A*C) ε u w F h J d := by
  intro T N hcmp
  obtain ⟨hN,hlog⟩ := matrix_pullback_det_deficit hM hs hY hU cY cU cV hmean hV hR hmod
  rw [Real.log_div (Complex.pos_iff.mp (hM.smul hs).det_pos).1.ne'
    (Complex.pos_iff.mp hN.det_pos).1.ne'] at hlog
  exact ⟨hN,horizontal_of_logdet hd hmax hN (hM.smul hs) f hunit hcmp hA (hlog.trans hsize) hop⟩

end MAKH.Paired
