module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (e : d → V) (u : V → ℝ) (p y : V) :
    hessian e (fun z => u (p + z)) y = hessian e u (p+y) :=
  translated_hessian e u p y

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (p : V) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall p s))
    (hdu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) :
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
    let a := errors ((2*K+B/2)/s) (C/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u p ∧ L 0 = fderiv ℝ u p ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly p (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball p (s*τ^i),
        |u z - Jet.poly p (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) :=
  polynomial_chain_at e hd hek E hκ h₁ hη hw u p f₀ hs hs₁ ht ht' hν hsmall hB hu hdu hg μ hr

example (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u : V → ℝ) (p : V) (f₀ : ℝ) {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hB : (|f₀| + Fintype.card ι * κ⁻¹ * ‖E - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ContinuousOn u (closedBall p s))
    (hdu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hg : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K)
    (μ : ℕ → ℝ)
    (hr : ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ E W (hessian e u z) - f₀| ≤ μ i) (hD : 0 ≤ D) (hμ : Summable μ) :
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹
    let a := errors ((2*K+B/2)/s) (C/τ^2) μ
    ∃ (c : ℕ → ℝ) (L : ℕ → V →L[ℝ] ℝ) (A : ℕ → V →L[ℝ] V →L[ℝ] ℝ),
      c 0 = u p ∧ L 0 = fderiv ℝ u p ∧
      (∃ t : ℝ, |t| ≤ B ∧ A 0 = t • innerSL ℝ) ∧ ‖A 0‖ ≤ B ∧
      (∀ i v w, A i v w = A i w v) ∧
      (∀ i x, op κ E W (hessian e (Jet.poly p (c i) (L i) (A i)) x) = f₀) ∧
      (∀ i, ∀ z ∈ ball p (s*τ^i),
        |u z - Jet.poly p (c i) (L i) (A i) z| ≤ a i * (s*τ^i)^2) ∧
      (∀ i, ‖A (i+1) - A i‖ ≤ D * a i) ∧
      Summable a ∧ Tendsto A atTop (𝓝 (Jet.d2 u p)) ∧
      (∀ i, ‖Jet.d2 u p - A i‖ ≤ D * ∑' j, a (i+j)) ∧
      ‖Jet.d2 u p‖ ≤ B + D * (2 * ((2*K+B/2)/s) + 2*(C/τ^2)*∑' i, μ i) :=
  hessian_chain_bound e hd hek E hκ h₁ hη hw u p f₀ hs hs₁ ht ht' hν hsmall hB hu hdu hg μ hr hD hμ
