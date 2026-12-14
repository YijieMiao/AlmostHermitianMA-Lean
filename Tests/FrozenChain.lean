module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (a c : ℝ) (μ : ℕ → ℝ) :
    errors a c μ 0 = a ∧ ∀ i, errors a c μ (i+1) = errors a c μ i/2 + c*μ i :=
  ⟨rfl,fun _ => rfl⟩

example {a c : ℝ} {μ : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : ∀ i, 0 ≤ μ i) (i : ℕ) : 0 ≤ errors a c μ i :=
  errors_nonneg ha hc hμ i

example {a c : ℝ} {μ : ℕ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : ∀ i, 0 ≤ μ i) (hs : Summable μ) :
    Summable (errors a c μ) ∧ (∑' i, errors a c μ i) ≤ 2*a + 2*c*∑' i, μ i :=
  errors_sum ha hc hμ hs

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall 0 s))
    (hdu : ∀ z ∈ ball (0:V) s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball (0:V) s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball (0:V) (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) :
    let a := errors ((2*K+B/2)/s) ((2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u 0 ∧ L 0 = fderiv ℝ u 0 ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly 0 (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball (0:V) (s*τ^i),
        |u z - Jet.poly 0 (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) :=
  polynomial_chain e hd hek E hκ h₁ hη hw u f₀ hs hs₁ ht ht' hν hsmall hB hu hdu hg μ hr
