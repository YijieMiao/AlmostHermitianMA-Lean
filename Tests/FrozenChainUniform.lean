module

import MAKH

open Matrix Metric Set Filter Topology MeasureTheory MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    {s τ K B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (μ : ℕ → ℝ) (hpos : ∀ i, 0 ≤ μ i) (hμ : Summable μ)
    (S : Set V) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : V → ℝ) (f₀ : V → ℝ) (E : V → Matrix ι ι ℂ) (W : V → Matrix d ι ℂ),
      (∀ p ∈ S, (gram (W p)).map Complex.ofReal ∈ window d η) →
      (∀ p ∈ S, (|f₀ p| + Fintype.card ι * κ⁻¹ * ‖E p - 1‖) /
        (Fintype.card d * (κ * (η/2))) ≤ B) →
      (∀ p ∈ S, ContinuousOn u (closedBall p s)) →
      (∀ p ∈ S, ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z) →
      (∀ p ∈ S, ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ K) →
      (∀ p ∈ S, ∀ i, ∀ z ∈ ball p (s*τ^i), |op κ (E p) (W p) (hessian e u z) - f₀ p| ≤ μ i) →
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ → ‖Jet.d2 u x - Jet.d2 u y‖ < ε :=
  chain_equicontinuous e hd hek hκ h₁ hη hs hs₁ ht ht' hν hsmall hK hB μ hpos hμ S ε hε

example (Ω : ℝ → ℝ) (R s τ J : ℝ) (i : ℕ) :
    residuals Ω R s τ J i = Ω (R * τ^i) + J * s * τ^i := rfl

example {Ω : ℝ → ℝ} {R s τ J : ℝ}
    (hR : 0 < R) (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1) (hJ : 0 ≤ J)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    (∀ i, 0 ≤ residuals Ω R s τ J i) ∧ Summable (residuals Ω R s τ J) ∧
    (∑' i, residuals Ω R s τ J i) ≤ Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| +
      J * s / (1-τ) :=
  residuals_sum hR hs ht ht' hJ hm hΩ hi
