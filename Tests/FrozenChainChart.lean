module

import MAKH

open Matrix Metric Set Filter Topology MeasureTheory MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

variable {X Y : Type*} [PseudoMetricSpace Y]

example (S : X → Set V) (u : X → V → ℝ)
    (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V) :
    chartValues S u Γ Q =
      hessianValues (fun i : Σ x, S x => u i.1) (fun i => (i.2 : V))
        (fun i => Γ i.1 i.2) (fun i => Q i.1 i.2) := rfl

set_option maxHeartbeats 1200000 in
example (e : OrthonormalBasis d ℝ V)
    (hpde : ∀ l L : ℝ, 0 < l → l ≤ L → DirichletOnUnit e l L ∧
      ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν)
    (S : X → Set V) (hne : ∃ x p, p ∈ S x)
    {c T C η s₀ r₀ L K M N A₀ E₀ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1) (hL : 0 < L) (hr₀ : L*s₀ ≤ r₀)
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀)
    (Ω : ℝ → ℝ) (hm : MonotoneOn Ω (Icc 0 r₀)) (hΩ : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ H₀ : ℝ, ∀ j : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : X → V → ℝ) (F : Y → ℝ) (ψ : X → V → Y) (G : X → V → ℝ) (b : ℝ)
      (E : X → V → Matrix ι ι ℂ) (W : X → V → Matrix d ι ℂ)
      (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V),
    let H := sSup (chartValues S u Γ Q)
    let A := fun x z => E x z + project (W x z) (hessian e (u x) z)
    BddAbove (chartValues S u Γ Q) →
    (∀ y z, dist y z ≤ r₀ → |F y - F z| ≤ Ω (dist y z)) →
    (∀ x p, p ∈ S x → ‖Q x p‖ ≤ M) →
    (∀ x p, p ∈ S x → ‖Γ x p‖ ≤ N) →
    (∀ x p, p ∈ S x → (gram (W x p)).map Complex.ofReal ∈ window d η) →
    (∀ x p, p ∈ S x → |F (ψ x p) + b - G x p| ≤ A₀) →
    (∀ x p, p ∈ S x → ‖E x p - 1‖ ≤ E₀) →
    (∀ x p, p ∈ S x → ContinuousOn (u x) (closedBall p s₀)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ContDiffAt ℝ 2 (u x) z) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖fderiv ℝ (u x) z‖ ≤ K) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, dist (ψ x z) (ψ x p) ≤ L * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, |G x z - G x p| ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖E x z - E x p‖ ≤ C * (1+H) * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      ‖project (W x z) - project (W x p)‖ ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀, ‖hessian e (u x) z‖ ≤ C * (1+H)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      (A x z).PosDef ∧ c ≤ (A x z).det.re ∧ (A x z).trace.re ≤ T) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s₀,
      (A x z).det.re = Real.exp (F (ψ x z) + b - G x z)) →
    H ≤ H₀ ∧ ∀ x ∈ S j, ∀ y ∈ S j, dist x y ≤ δ → ‖Jet.d2 (u j) x - Jet.d2 (u j) y‖ < ε :=
  chart_estimates e hpde S hne hc hT hC hη hη₁ hs₀ hs₁ hL hr₀ hK hA₀ hE₀ Ω hm hΩ hi
