module
import MAKH

open MAKH MAKH.Sharp
open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section

open MAKH.Frozen
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "X" => Space (Fin (n+1))


example (ι : Type*) [Fintype ι] [DecidableEq ι] (p : X)
    {R c T η C : ℝ} (hr : 0 < R) (hr' : R ≤ 1) (hc : 0 < c) (ht : 0 < T)
    (hη : 0 < η) (hC : 0 ≤ C)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (U M K : ℝ≥0) :
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ D : ℝ≥0,
    ∀ (u f : X → ℝ) (E : X → Matrix ι ι ℂ) (W : X → Matrix I ι ℂ),
      (∀ x ∈ closedBall p R, ContDiffAt ℝ 3 u x) →
      (∀ x ∈ closedBall p R, |u x| ≤ U) →
      (∀ x ∈ closedBall p R, ‖Jet.d2 u x‖ ≤ M) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, dist x y ≤ ρ →
        ‖Jet.d2 u x - Jet.d2 u y‖ < t) →
      (∀ x ∈ closedBall p R, (gram (W x)).map Complex.ofReal ∈ window I η) →
      (∀ x ∈ closedBall p R, ‖project (W x)‖ ≤ C) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ‖E x - E y‖ ≤ C * dist x y ^ (α:ℝ)) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
        ‖project (W x) - project (W y)‖ ≤ C * dist x y ^ (α:ℝ)) →
      HolderOnWith K α f (closedBall p R) →
      (∀ x ∈ closedBall p R, let A := E x + project (W x) (N u x)
        A.PosDef ∧ c ≤ A.det.re ∧ A.trace.re ≤ T ∧ A.det.re = Real.exp (f x)) →
      HolderOnWith D α (Jet.d2 u) (closedBall p (R/2)) :=
  exact_ma ι p hr hr' hc ht hη hC hα hα' U M K
