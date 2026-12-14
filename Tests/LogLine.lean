module

import MAKH

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

-- The comparison and expansion of Section 2, lines 302–314.
example {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hab : A ≤ B) :
    ∃ h : (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹).IsHermitian,
      (∀ i, 1 ≤ h.eigenvalues i) ∧ A.det ≤ B.det :=
  MAKH.log_line_relative_spectrum hA hab

example (A : Matrix ι ι 𝕜) {E : Matrix ι ι 𝕜} (hE : E.IsHermitian) :
    (CFC.sqrt A⁻¹ * E * CFC.sqrt A⁻¹).IsHermitian :=
  MAKH.log_line_hermitian A hE

example {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) (s : ℝ) :
    RCLike.re (A + s • E).det =
      RCLike.re A.det * ∏ i, (1 + s * (MAKH.log_line_hermitian A hE).eigenvalues i) :=
  MAKH.log_line_det hA hE s

example {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    ∀ᶠ s : ℝ in 𝓝 0, Real.log (RCLike.re (A + s • E).det) =
      Real.log (RCLike.re A.det) +
        ∑ i, Real.log (1 + s * (MAKH.log_line_hermitian A hE).eigenvalues i) :=
  MAKH.log_line_expand hA hE

example {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (fun s : ℝ ↦ Real.log (RCLike.re (A + s • E).det))
      (RCLike.re (A⁻¹ * E).trace) 0 :=
  MAKH.log_line_deriv hA hE

example {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (deriv (fun s : ℝ ↦ Real.log (RCLike.re (A + s • E).det)))
      (-(∑ i, (MAKH.log_line_hermitian A hE).eigenvalues i ^ 2)) 0 :=
  MAKH.log_line_second hA hE

example {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) ≤
      RCLike.re (A⁻¹ * (B - A)).trace :=
  MAKH.log_line_support hA hB

example : ConcaveOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ Real.log (RCLike.re A.det)) :=
  MAKH.log_line_concave

-- Direct specializations to both scalar fields.
example {A E : Matrix ι ι ℝ} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (fun s : ℝ ↦ Real.log (A + s • E).det) (A⁻¹ * E).trace 0 :=
  MAKH.log_line_deriv hA hE

example {A E : Matrix ι ι ℂ} (hA : A.PosDef) (hE : E.IsHermitian) :
    HasDerivAt (deriv (fun s : ℝ ↦ Real.log (A + s • E).det.re))
      (-(∑ i, (MAKH.log_line_hermitian A hE).eigenvalues i ^ 2)) 0 :=
  MAKH.log_line_second hA hE

-- Contact-set comparison at lines 410–419.
example {S J : Matrix ι ι ℝ} (hS : S.PosDef) (hJ : Jᵀ * J = 1) :
    Real.log S.det ≤ Real.log ((1 / 2 : ℝ) • (S + Jᵀ * S * J)).det :=
  MAKH.log_line_orthogonal hS hJ

example {S J : Matrix ι ι ℝ} (hS : S.PosSemidef) (hJ : Jᵀ * J = 1) :
    S.det ≤ ((1 / 2 : ℝ) • (S + Jᵀ * S * J)).det :=
  MAKH.det_orthogonal_midpoint hS hJ

example {A E : Matrix ι ι 𝕜} (hA : A.PosDef) (hE : E.IsHermitian) :
    ∀ᶠ s : ℝ in 𝓝 0, (A + s • E).PosDef :=
  MAKH.log_line_pos_near hA hE
