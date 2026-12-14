module

public import MAKH.PairedMatrix

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ

/-- Contraction in the distinguished radial complex line. -/
def contraction (i : ι) (t : ℝ) : M :=
  diagonal (fun j => if j = i then (↑(1-t:ℝ) : ℂ) else 1)

def T (i : ι) (t : ℝ) (X : V) : V :=
  WithLp.toLp 2 (contraction i t *ᵥ X.ofLp)

def radial (i : ι) : V := EuclideanSpace.single i 1

def J (X : V) : V := Complex.I • X

def val (A : M) (X : V) : ℝ := matVal A X.ofLp

omit [DecidableEq ι] in
theorem J_norm (X : V) : ‖J X‖ = ‖X‖ := by simp [J,norm_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem J_sq (X : V) (i : ι) :
    (X i).re ^ 2 + (J X i).re ^ 2 = ‖X i‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [J,Complex.normSq_apply,pow_two]

theorem J_T (X : V) (i : ι) (t : ℝ) : J (T i t X) = T i t (J X) := by
  ext j
  simp [T,J,mulVec_smul]

theorem T_coord (i : ι) (t : ℝ) (X : V) : (T i t X i).re - (X i).re = -t * (X i).re := by
  simp [T,contraction,mulVec_diagonal]
  ring

omit [Fintype ι] in
theorem radial_coord (i : ι) : radial i i = 1 := by simp [radial,EuclideanSpace.single]

theorem radial_norm (i : ι) : ‖radial i‖ = 1 := by simp [radial,EuclideanSpace.single]

omit [Fintype ι] in
theorem radial_J (i : ι) : (J (radial i) i).re = 0 := by simp [J,radial_coord]

theorem T_le (i : ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (X : V) :
    ‖T i t X‖ ≤ ‖X‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [T,WithLp.ofLp_toLp,contraction,mulVec_diagonal,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-t)]
    linarith
  · simp

theorem T_shift (i : ι) {t : ℝ} (ht : 0 ≤ t) (X : V) : ‖T i t X - X‖ = t * ‖X i‖ := by
  have he : T i t X - X = EuclideanSpace.single i (-(t:ℂ) * X i) := by
    apply PiLp.ext
    intro j
    by_cases h : j = i
    · subst j
      simp [T,contraction,mulVec_diagonal,EuclideanSpace.single]
      ring
    · simp [T,contraction,mulVec_diagonal,EuclideanSpace.single,h]
  rw [he]
  simp [EuclideanSpace.single, abs_of_nonneg ht]

theorem T_radial (i : ι) (t : ℝ) : T i t (radial i) = (1-t:ℝ) • radial i := by
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [T,contraction,mulVec_diagonal,radial_coord,Complex.real_smul]
  · simp [T,contraction,radial,EuclideanSpace.single,h]

theorem det_T (i : ι) (t : ℝ) : (contraction i t).det = (↑(1-t:ℝ) : ℂ) := by
  simp [contraction,det_diagonal]

theorem val_pull (A : M) (i : ι) (t : ℝ) (X : V) :
    val (star (contraction i t) * A * contraction i t) X = val A (T i t X) := by
  unfold val matVal T
  rw [WithLp.ofLp_toLp,Matrix.star_eq_conjTranspose,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]

omit [DecidableEq ι] in
theorem val_smul (A : M) (a : ℝ) (X : V) : val (a • A) X = a * val A X := by
  unfold val matVal
  rw [smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq ι] in
theorem val_scale (A : M) (a : ℝ) (X : V) : val A (a • X) = a^2 * val A X := by
  unfold val matVal
  change (star (a • X.ofLp) ⬝ᵥ A *ᵥ (a • X.ofLp)).re = _
  rw [star_smul,star_trivial,mulVec_smul,smul_dotProduct,dotProduct_smul,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem log_gain (i : ι) {A B : M} (hA : A.PosDef) (hB : B.PosDef)
    {c t : ℝ} (hc : 0 < c) (ht : 1-t = c⁻¹)
    (h : ∀ X : V, ‖X‖ = 1 → val B (T i t X) ≤ c * val A X) :
    let y := val B (T i t (radial i))
    let x := c * val A (radial i)
    x - y ≤ (Real.log A.det.re - Real.log B.det.re +
      (Fintype.card ι + 2 : ℝ) * Real.log c) * x := by
  let f := WithLp.linearEquiv 2 ℝ (ι → ℂ)
  have hu : IsUnit (contraction i t) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_T,ht]
    exact isUnit_iff_ne_zero.mpr (by simp [hc.ne'])
  have hn := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hB
  have ho : star (contraction i t) * B * contraction i t ≤ c • A := by
    refine order_of_unit hn.isHermitian (hA.smul hc).isHermitian f ?_
    intro X hx
    change val _ X ≤ val _ X
    rw [val_pull,val_smul]
    exact h X hx
  have hh := matVal_mono (matrix_gap_le_log_det_gap hn ho).2 (radial i).ofLp
  rw [matrix_log_det_smul hA hc,matrix_log_det_congruence hB hu,det_T,ht,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),Real.log_inv] at hh
  unfold matVal at hh
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at hh
  change val (c • A) (radial i) - val _ (radial i) ≤ val (_ • c • A) (radial i) at hh
  rw [val_pull,val_smul,val_smul,val_smul] at hh
  dsimp
  convert hh using 2
  ring

end MAKH.TwoPoint



