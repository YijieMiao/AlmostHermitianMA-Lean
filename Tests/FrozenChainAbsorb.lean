module

import MAKH

open Matrix Metric Set Filter Topology MeasureTheory MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*}

example (u : X → V → ℝ) (p : X → V) (Γ : X → V →L[ℝ] V →L[ℝ] V) (Q : X → V →L[ℝ] V) (b : ℝ) :
    b ∈ hessianValues u p Γ Q ↔ ∃ (x : X) (v w : V), ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      b = |Chart.realHessian (Γ x) (u x) (p x) (Q x v) (Q x w)| := Iff.rfl

example (u : V → ℝ) (p : V) (Γ : V →L[ℝ] V →L[ℝ] V) (Q : V →L[ℝ] V) {K M N : ℝ}
    (hg : ‖fderiv ℝ u p‖ ≤ K) (hQ : ‖Q‖ ≤ M) (hΓ : ‖Γ‖ ≤ N)
    {v w : V} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |Chart.realHessian Γ u p (Q v) (Q w)| ≤ M^2 * (‖Jet.d2 u p‖ + K*N) :=
  covariant_estimate u p Γ Q hg hQ hΓ hv hw

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

example [Nonempty X] (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η) (hD : 0 ≤ D)
    {s τ R B K M N J : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hR : 0 < R) (hJ : 0 ≤ J)
    (habs : 2 * (M^2 * D) * ((2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2 * J) *
      s / (1-τ) ≤ 1/2)
    (Ω : ℝ → ℝ) (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R))
    (p : X → V) (u : X → V → ℝ) (f₀ : X → ℝ)
    (E : X → Matrix ι ι ℂ) (W : X → Matrix d ι ℂ)
    (Γ : X → V →L[ℝ] V →L[ℝ] V) (Q : X → V →L[ℝ] V)
    (hQ : ∀ x, ‖Q x‖ ≤ M) (hΓ : ∀ x, ‖Γ x‖ ≤ N)
    (hw : ∀ x, (gram (W x)).map Complex.ofReal ∈ window d η)
    (hB : ∀ x, (|f₀ x| + Fintype.card ι * κ⁻¹ * ‖E x - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ∀ x, ContinuousOn (u x) (closedBall (p x) s))
    (hdu : ∀ x, ∀ z ∈ ball (p x) s, ContDiffAt ℝ 2 (u x) z)
    (hg : ∀ x, ∀ z ∈ ball (p x) s, ‖fderiv ℝ (u x) z‖ ≤ K)
    (hfin : BddAbove (hessianValues u p Γ Q)) :
    let H := sSup (hessianValues u p Γ Q)
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2
    (∀ x i, ∀ z ∈ ball (p x) (s*τ^i),
      |op κ (E x) (W x) (hessian e (u x) z) - f₀ x| ≤
        Ω (R*τ^i) + J*(1+H)*(s*τ^i)) →
    H ≤ 2 * (M^2 * (B + D * (2 * ((2*K+B/2)/s) + 2*C *
      (Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| + J*s/(1-τ))) + K*N)) :=
  chain_absorb e hd hek hκ h₁ hη hD hs hs₁ ht ht' hν hsmall hR hJ habs Ω hm hΩ hi
    p u f₀ E W Γ Q hQ hΓ hw hB hu hdu hg hfin
