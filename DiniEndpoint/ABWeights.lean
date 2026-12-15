module

public import MAKH.LogLine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The determinant and the third derivative terms

Finite-dimensional algebra for the weighted real eigenvalue calculation.
The derivative decomposition and the geometry at the point enter as
explicit hypotheses. The statements do not assume uniform lower bounds
for the complex eigenvalues.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace MAKH.AB

set_option maxHeartbeats 1100000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Contribution of one row to the determinant term. -/
def G (l gi : ℝ) (g : ι → ℝ) (B : ι → ℂ) : ℝ :=
  ∑ j, 2 * ‖B j‖^2 / (l * (gi + g j))

/-- Contribution of the other real eigendirections.
The indices in κ omit the top direction. -/
def U (l : ℝ) (a : κ → ℝ) (d : κ → ℂ) : ℝ :=
  ∑ k, 2 * ‖d k‖^2 / (l * (l - a k + 1))

omit [Fintype ι] in
/-- Norm symmetry for Hermitian increments. -/
theorem hermitian_norm_swap {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (i j : ι) :
    ‖B j i‖ = ‖B i j‖ := by
  have h : conj (B i j) = B j i := hB.apply j i
  rw [← h, Complex.norm_conj]

/-- Splitting the quadratic expression into rows by interchanging the
indices. No differentiability assumption on a matrix field is used. -/
theorem determinant_rows {l : ℝ} (hl : 0 < l) {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (∑ i, ∑ j, (g i)⁻¹ * (g j)⁻¹ * ‖B i j‖^2) / l =
    ∑ i, (g i)⁻¹ * G l (g i) g (B i) := by
  let f (i j : ι) := (g i)⁻¹ * (2 * ‖B i j‖^2 / (l * (g i + g j)))
  have hpair (i j : ι) :
      (g i)⁻¹ * (g j)⁻¹ * ‖B i j‖^2 / l = (f i j + f j i) / 2 := by
    unfold f
    rw [hermitian_norm_swap hB i j]
    have hi := hg i
    have hj := hg j
    rw [add_comm (g j) (g i)]
    field_simp
    ring
  have hid : (∑ i, (g i)⁻¹ * G l (g i) g (B i)) = ∑ i, ∑ j, f i j := by
    simp only [G,f,Finset.mul_sum]
  rw [hid, div_eq_mul_inv, Finset.sum_mul]
  simp only [Finset.sum_mul]
  have hpair' (i j : ι) :
      (g i)⁻¹ * (g j)⁻¹ * ‖B i j‖^2 * l⁻¹ = (f i j + f j i) / 2 := by
    rw [← div_eq_mul_inv, hpair]
  simp only [hpair']
  have hs : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,hs]
  ring

/-- The second-variation trace with the inverse diagonal matrix gives
the row expression in the preceding identity. -/
theorem determinant_trace_rows [DecidableEq ι] {l : ℝ} (hl : 0 < l)
    {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    let D : Matrix ι ι ℂ := Matrix.diagonal fun i => ((g i)⁻¹ : ℝ)
    (Matrix.trace ((D * B) * (D * B))).re / l =
    ∑ i, (g i)⁻¹ * G l (g i) g (B i) := by
  intro D
  rw [← determinant_rows hl hg hB]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold D
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  have hswap : conj (B i j) = B j i := hB.apply j i
  rw [← hswap, mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Weighted complex Cauchy--Schwarz on a finite index type. -/
theorem weighted_complex_cs (c z : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ‖∑ i, c i * z i‖^2 ≤
      (∑ i, w i * ‖c i‖^2) * ∑ i, ‖z i‖^2 / w i := by
  let a (i : ι) := Real.sqrt (w i) * ‖c i‖
  let b (i : ι) := ‖z i‖ / Real.sqrt (w i)
  have ha (i : ι) : a i ^ 2 = w i * ‖c i‖^2 := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (hw i).le]
  have hb (i : ι) : b i ^ 2 = ‖z i‖^2 / w i := by
    unfold b
    rw [div_pow, Real.sq_sqrt (hw i).le]
  have hab (i : ι) : ‖c i * z i‖ = a i * b i := by
    unfold a b
    rw [norm_mul]
    have hp := Real.sqrt_pos.mpr (hw i)
    field_simp
  have h := norm_sum_le Finset.univ (fun i => c i * z i)
  simp only [hab] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [ha,hb] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hcs

open scoped ComplexOrder MatrixOrder

/-- Trace of the square, with eigenvalues counted with multiplicity. -/
theorem trace_square [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M * M).trace.re = ∑ i, hM.eigenvalues i ^ 2 := by
  conv_lhs =>
    rw [hM.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- The actual second derivative of the logarithmic determinant in
the Hermitian direction B, with precisely the weights of Step 2. -/
theorem logdet_second_rows [DecidableEq ι] {l : ℝ} (hl : 0 < l)
    {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    let A : Matrix ι ι ℂ := Matrix.diagonal fun i => (g i : ℂ);
    -deriv (deriv fun t : ℝ => Real.log (A + t • B).det.re) 0 / l =
      ∑ i, (g i)⁻¹ * G l (g i) g (B i) := by
  intro A
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => ((g i)⁻¹ : ℝ)
  have hA : A.PosDef := Matrix.PosDef.diagonal (fun i => RCLike.ofReal_pos.mpr (hg i))
  have hD : A⁻¹ = D := by
    apply Matrix.inv_eq_left_inv
    unfold D A
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hg i).ne', Complex.ofReal_one]
  let R := CFC.sqrt A⁻¹
  have hr : R * R = D := (CFC.sqrt_mul_sqrt_self _ hA.inv.posSemidef.nonneg).trans hD
  have ht : (R * B * R * (R * B * R)).trace = (D * B * (D * B)).trace := by
    rw [Matrix.trace_mul_cycle' (R*B*R) (R*B) R, ← mul_assoc R (R*B*R) (R*B),
      ← mul_assoc R (R*B) R, ← mul_assoc R R B, hr, mul_assoc (D*B) R (R*B),
      ← mul_assoc R R B, hr]
  change -deriv (deriv fun t : ℝ => Real.log (RCLike.re (A + t • B).det)) 0 / l = _
  rw [(log_line_second hA hB).deriv, neg_neg, ← trace_square (log_line_hermitian A hB), ht]
  exact determinant_trace_rows hl hg hB

/-- Principal third derivative term in a fixed complex row. -/
def rowTerm (z : κ → ℝ) (v : ι → ℂ) (d : κ → ℂ) (B : ι → ℂ) : ℂ :=
  -Complex.I * (∑ k, (z k : ℂ) * d k) +
    (Real.sqrt 2 : ℂ) * ∑ j, conj (v j) * B j

def rowCoeff (l gi : ℝ) (a : κ → ℝ) (g : ι → ℝ) (z : κ → ℝ) (v : ι → ℂ) : ℝ :=
  (∑ k, (l - a k + 1) / (2*l) * z k ^ 2) + ∑ j, (gi + g j) / l * ‖v j‖^2

/-- Applying the single weighted Cauchy inequality to the disjoint union
of the real and complex directions retains both precise coefficients. -/
theorem row_cauchy {l gi : ℝ} (hl : 0 < l) (hi : 0 < gi)
    {a : κ → ℝ} (ha : ∀ k, a k ≤ l) {g : ι → ℝ} (hg : ∀ j, 0 < g j)
    (z : κ → ℝ) (v : ι → ℂ) (d : κ → ℂ) (B : ι → ℂ) :
    ‖rowTerm z v d B‖^2 / l^2 ≤ rowCoeff l gi a g z v * (U l a d + G l gi g B) := by
  let c : κ ⊕ ι → ℂ := Sum.elim (fun k => -Complex.I * (z k : ℂ))
    (fun j => (Real.sqrt 2 : ℂ) * conj (v j))
  let x := Sum.elim d B
  let w : κ ⊕ ι → ℝ := Sum.elim (fun k => (l - a k + 1)/(2*l))
    (fun j => (gi + g j)/(2*l))
  have hw : ∀ i, 0 < w i := by
    rintro (k|j)
    · change 0 < (l - a k + 1)/(2*l)
      exact div_pos (by linarith only [ha k]) (by positivity)
    · change 0 < (gi + g j)/(2*l)
      exact div_pos (add_pos hi (hg j)) (by positivity)
  have hc : ∑ i, c i * x i = rowTerm z v d B := by
    rw [Fintype.sum_sum_type]
    simp only [c,x,rowTerm,Sum.elim_inl,Sum.elim_inr, Finset.mul_sum, mul_assoc]
  have hb : ∑ i, w i * ‖c i‖^2 = rowCoeff l gi a g z v := by
    rw [Fintype.sum_sum_type]
    unfold rowCoeff
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      simp only [c,w,Sum.elim_inl,norm_mul,norm_neg,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [c,w,Sum.elim_inr,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        mul_pow,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
  have hv : ∑ i, ‖x i‖^2 / w i = (U l a d + G l gi g B) * l^2 := by
    rw [Fintype.sum_sum_type,add_mul]
    simp only [U,G,Finset.sum_mul,x,w,Sum.elim_inl,Sum.elim_inr]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      have hp : 0 < l - a k + 1 := by linarith only [ha k]
      field_simp
    · apply Finset.sum_congr rfl
      intro j _
      have hp := hg j
      field_simp
  have h := weighted_complex_cs c x w hw
  rw [hc,hb,hv,← mul_assoc] at h
  exact (div_le_iff₀ (by positivity : 0 < l^2)).mpr h

/-- Evaluation of the Cauchy coefficient. The input `hA` is the geometric
identity evaluated at the real top direction. Its `H(JV,JV)` component
cancels out, including the precise constant term 3/2. -/
theorem row_cancel {l gi driftV : ℝ} (hl : 0 < l)
    (a : κ → ℝ) (g : ι → ℝ) (z : κ → ℝ) (v : ι → ℂ)
    (hz : ∑ k, z k ^ 2 = 1) (hv : ∑ j, ‖v j‖^2 = 1)
    (hA : ∑ j, g j * ‖v j‖^2 =
      1 + (l + (∑ k, a k * z k ^ 2) + driftV)/2) :
    rowCoeff l gi a g z v = 1 + (gi + 3/2 + driftV/2) / l := by
  have hreal : (∑ k, (l - a k + 1) / (2*l) * z k ^ 2) =
      ((l+1) * (∑ k, z k^2) - ∑ k, a k * z k^2)/(2*l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcomplex : (∑ j, (gi + g j) / l * ‖v j‖^2) =
      (gi * (∑ j, ‖v j‖^2) + ∑ j, g j * ‖v j‖^2)/l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [rowCoeff,hreal,hcomplex,hz,hv,hA]
  field_simp
  ring

/-- Absorb the error made by interchanging derivatives, before summing
over complex directions. -/
theorem row_young {l ε C : ℝ} {ξ T : ℂ}
    (hl : 0 < l) (hε : 0 < ε) (herr : ‖ξ-T‖ ≤ C*l) :
    (1-ε) * (‖ξ‖^2/l^2) - C^2/ε ≤ ‖T‖^2/l^2 := by
  have hdiff := mul_le_mul_of_nonneg_left ((norm_sub_norm_le ξ T).trans herr) (norm_nonneg ξ)
  have h0 : ‖ξ‖^2 - 2*(C*l)*‖ξ‖ ≤ ‖T‖^2 := by
    linarith only [hdiff,sq_nonneg (‖ξ‖ - ‖T‖)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h0 hε.le, sq_nonneg (ε*‖ξ‖ - C*l)]

/-- Loss from division by the Cauchy coefficient. After multiplying
through by the positive denominator, the excess is the square
`(2 * ε + s)^2`. -/
theorem row_absorb {ε s u g w A : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hs : 0 ≤ s)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hA : 0 ≤ A)
    (h : (1-ε)*w-A ≤ (1+ε+s)*(u+g)) :
    -4*ε*w - s*w - A ≤ (1-ε)*u + g - (1+ε)*w := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+ε+s by positivity)
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hε')
  have h2 := mul_nonneg (mul_nonneg hε (show 0 ≤ 1+ε+s by positivity)) hg
  have h3 := mul_nonneg (show 0 ≤ 2*ε+s by positivity) hA
  have h4 := mul_nonneg (sq_nonneg (2*ε+s)) hw
  linarith only [h1,h2,h3,h4]

/-- Row estimate with no lower spectral cutoff. In the geometric
application `ξ` is the derivative of the largest real eigenvalue. -/
theorem third_row {l gi ε C driftV : ℝ} (hl : 0 < l) (hi : 0 < gi)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    {a : κ → ℝ} (ha : ∀ k, a k ≤ l) {g : ι → ℝ} (hg : ∀ j, 0 < g j)
    (z : κ → ℝ) (v : ι → ℂ) (d : κ → ℂ) (B : ι → ℂ) (ξ : ℂ)
    (hz : ∑ k, z k ^ 2 = 1) (hv : ∑ j, ‖v j‖^2 = 1)
    (hA : ∑ j, g j * ‖v j‖^2 =
      1 + (l + (∑ k, a k * z k ^ 2) + driftV)/2)
    (hsmall : 3/2 + driftV/2 ≤ ε*l)
    (herr : ‖ξ - rowTerm z v d B‖ ≤ C*l) :
    -4*ε*(‖ξ‖^2/l^2) - (gi/l)*(‖ξ‖^2/l^2) - C^2/ε ≤
      (1-ε)*U l a d + G l gi g B - (1+ε)*(‖ξ‖^2/l^2) := by
  have hu : 0 ≤ U l a d := by
    apply Finset.sum_nonneg
    intro k _
    have hp : 0 < l - a k + 1 := by linarith only [ha k]
    positivity
  have hb : 0 ≤ G l gi g B := by
    apply Finset.sum_nonneg
    intro j _
    have hp := hg j
    positivity
  refine row_absorb hε.le hε' (by positivity) hb (by positivity) (by positivity) ?_
  refine (row_young hl hε herr).trans ((row_cauchy hl hi ha hg z v d B).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg hu hb)
  rw [row_cancel hl a g z v hz hv hA]
  field_simp
  linarith only [hsmall]

/-- Full third-derivative inequality in real and complex indices.
In the last term the factor `(g i)⁻¹` has canceled, leaving an
unweighted sum of squared derivatives divided by `l`. -/
theorem third_derivatives {l ε C driftV : ℝ} (hl : 0 < l)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    {a : κ → ℝ} (ha : ∀ k, a k ≤ l) {g : ι → ℝ} (hg : ∀ j, 0 < g j)
    (z : κ → ℝ) (v : ι → ℂ) (d : ι → κ → ℂ) (B : Matrix ι ι ℂ) (ξ : ι → ℂ)
    (hz : ∑ k, z k ^ 2 = 1) (hv : ∑ j, ‖v j‖^2 = 1)
    (hA : ∑ j, g j * ‖v j‖^2 =
      1 + (l + (∑ k, a k * z k ^ 2) + driftV)/2)
    (hsmall : 3/2 + driftV/2 ≤ ε*l)
    (herr : ∀ i, ‖ξ i - rowTerm z v (d i) (B i)‖ ≤ C*l) :
    let W := fun i => ‖ξ i‖^2/l^2;
    -4*ε * (∑ i, (g i)⁻¹ * W i) - l⁻¹ * (∑ i, W i) - C^2/ε * (∑ i, (g i)⁻¹) ≤
      ∑ i, (g i)⁻¹ * ((1-ε)*U l a (d i) + G l (g i) g (B i) - (1+ε)*W i) := by
  intro W
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hf : (g i)⁻¹ * (g i/l) = l⁻¹ := by
    have hp := hg i
    field_simp
  have h := mul_le_mul_of_nonneg_left
    (third_row hl (hg i) hε hε' ha hg z v (d i) (B i) (ξ i) hz hv hA hsmall (herr i))
    (inv_nonneg.mpr (hg i).le)
  unfold W
  linarith only [h,congrArg (fun r => r * (‖ξ i‖^2/l^2)) hf]

/-- The last estimate of Step 2 before splitting the second derivative
of the logarithmic determinant into complex rows. -/
theorem third_derivatives_logdet [DecidableEq ι] {l ε C driftV : ℝ} (hl : 0 < l)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    {a : κ → ℝ} (ha : ∀ k, a k ≤ l) {g : ι → ℝ} (hg : ∀ j, 0 < g j)
    (z : κ → ℝ) (v : ι → ℂ) (d : ι → κ → ℂ) (B : Matrix ι ι ℂ) (ξ : ι → ℂ)
    (hB : B.IsHermitian) (hz : ∑ k, z k ^ 2 = 1) (hv : ∑ j, ‖v j‖^2 = 1)
    (hA : ∑ j, g j * ‖v j‖^2 =
      1 + (l + (∑ k, a k * z k ^ 2) + driftV)/2)
    (hsmall : 3/2 + driftV/2 ≤ ε*l)
    (herr : ∀ i, ‖ξ i - rowTerm z v (d i) (B i)‖ ≤ C*l) :
    let A : Matrix ι ι ℂ := Matrix.diagonal fun i => (g i : ℂ)
    let W := fun i => ‖ξ i‖^2/l^2;
    -4*ε * (∑ i, (g i)⁻¹ * W i) - l⁻¹ * (∑ i, W i) - C^2/ε * (∑ i, (g i)⁻¹) ≤
      (∑ i, (g i)⁻¹ * ((1-ε)*U l a (d i) - (1+ε)*W i)) -
        deriv (deriv fun t : ℝ => Real.log (A + t • B).det.re) 0 / l := by
  intro A W
  refine (third_derivatives hl hε hε' ha hg z v d B ξ hz hv hA hsmall herr).trans_eq ?_
  rw [sub_eq_add_neg (∑ i, (g i)⁻¹ * ((1-ε)*U l a (d i) - (1+ε)*W i)), ← neg_div,
    logdet_second_rows hl hg hB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold W
  ring

end MAKH.AB
