module
import MAKH

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH MAKH.GeoPath
open scoped ContDiff Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

local notation "I₀" => 𝓘(ℝ,E)

example [CompactSpace M] :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ CurvatureBound I₀ M K ∧
      ∀ x y : M, 0 < dist x y → dist x y < R →
      ∃ (U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y) (e : TangentSpace I₀ x),
      ‖e‖ = 1 ∧
      (∃ (r : ℝ) (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)),
        dist x y < r ∧ (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) ∧
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I₀ (segment I₀ r x y) t) ∧
      ∀ (φ : M → ℝ) (Φ ψ : ℝ → ℝ) {L S b p q l D : ℝ}
        (_hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
        (_hS : dist x y < S) (_hL : 0 ≤ L)
        (_hΦ : ContDiffAt ℝ 2 Φ (φ x)) (_hψ : ContDiffAt ℝ 2 ψ (dist x y))
        (_hl : l = deriv Φ (φ x)) (_hb : deriv (deriv Φ) (φ x) = -b * l)
        (_hp : p = dist x y * deriv ψ (dist x y) / ψ (dist x y))
        (_hq : q = (dist x y)^2 * deriv (deriv ψ) (dist x y) / ψ (dist x y))
        (_hp' : 0 ≤ p) (_hψpos : 0 < ψ (dist x y))
        (_hD : D = L * Real.exp (Φ (φ x)) * ψ (dist x y))
        (_hmax : IsLocalMax (TwoPoint.score φ (fun z ↦ Real.exp (Φ (φ z))) ψ L S) (x,y))
        (X Y : TangentSpace I₀ x),
        let dx := fderiv ℝ (localPotential E φ x) (chartAt E x x) X
        let dy := fderiv ℝ (localPotential E φ y) (chartAt E y y) (U Y)
        let Hx := Chart.realHessian (chartGamma E x) (localPotential E φ x) (chartAt E x x) X X
        let Hy := Chart.realHessian (chartGamma E y) (localPotential E φ y) (chartAt E y y) (U Y) (U Y)
        let δ := inner ℝ e Y - inner ℝ e X
        let d := dist x y
        dy - (1 + l * D) * dx = p * D / d * δ ∧
        Hy - (1 + l * D) * Hx ≤
          D / d^2 * (p * ‖Y-X‖^2 + (q-p) * δ^2 +
            2*p*l*d * dx * δ + (l^2-b*l) * d^2 * dx^2) +
            4*p*K*D * (‖X‖^2 + ‖Y‖^2) :=
  uniform_contact
