module

import MAKH

open Matrix Set MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ η : ℝ} {d : Type*} [Fintype d] [DecidableEq d]

example (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    op κ E W N = sInf ((fun T : Matrix ι ι ℂ =>
      Real.log T.det.re + (T⁻¹ * (E + project W N - T)).trace.re) ''
        Icc (κ • (1 : Matrix ι ι ℂ)) (κ⁻¹ • (1 : Matrix ι ι ℂ))) := rfl

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ)
    (N : Matrix d d ℝ) (h : E + project W N ∈ window ι κ) :
    op κ E W N = Real.log (E + project W N).det.re :=
  op_exact hκ h₁ E W h

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    ConcaveOn ℝ univ (op κ E W) := op_concave hκ h₁ E W

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    Continuous (op κ E W) := op_continuous hκ h₁ E W

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E D : Matrix ι ι ℂ)
    (W V : Matrix d ι ℂ) (N : Matrix d d ℝ) :
    |op κ E W N - op κ D V N| ≤ Fintype.card ι * κ⁻¹ *
      (‖E - D‖ + ‖project W - project V‖ * ‖N‖) :=
  op_variation hκ h₁ E D W V N

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ)
    (hw : (gram W).map Complex.ofReal ∈ window d η) (P N : Matrix d d ℝ)
    (hN : N.PosSemidef) :
    κ * (η/2) * N.trace ≤ op κ E W (P+N) - op κ E W P ∧
      op κ E W (P+N) - op κ E W P ≤ κ⁻¹ * (η⁻¹/2) * N.trace :=
  op_elliptic hκ h₁ E hw P hN

example {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (hne : S.Nonempty) (W : X → Matrix d ι ℂ) (hw : ContinuousOn W S)
    (hi : ∀ x ∈ S, Function.Injective (fun v => v ᵥ* frame (W x)))
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ κ l L : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < l ∧ 0 < L ∧
      ∀ x ∈ S, ∀ E : Matrix ι ι ℂ,
        let F := op κ E (W x)
        ConcaveOn ℝ univ F ∧ Continuous F ∧
        (∀ P N : Matrix d d ℝ, N.PosSemidef →
          l * N.trace ≤ F (P+N) - F P ∧ F (P+N) - F P ≤ L * N.trace) ∧
        (∀ N : Matrix d d ℝ, let A := E + project (W x) N
          A.PosDef → c ≤ A.det.re → A.trace.re ≤ T → F N = Real.log A.det.re) :=
  uniform_extension hs hne W hw hi hc hT

example [Nonempty d] (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) (hw : (gram W).map Complex.ofReal ∈ window d η)
    (f₀ : ℝ) :
    ∃ t : ℝ, op κ E W (t • 1) = f₀ ∧
      |t| ≤ |f₀ - op κ E W 0| / (Fintype.card d * (κ * (η/2))) :=
  initial_scalar hκ h₁ hη E hw f₀

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (E : Matrix ι ι ℂ) (W : Matrix d ι ℂ) :
    |op κ E W 0| ≤ Fintype.card ι * κ⁻¹ * ‖E - 1‖ :=
  op_zero_bound hκ h₁ E W
