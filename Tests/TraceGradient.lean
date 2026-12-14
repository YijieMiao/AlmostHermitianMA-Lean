module
import MAKH
import Mathlib.Util.AssertNoSorry
noncomputable section
open Bundle Metric Set TauCeti.Manifold
open scoped RealInnerProductSpace Manifold ContDiff NNReal
open MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
example {φ : M → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖)
    (x : M) : ‖mvfderiv I₀ φ x‖ ≤ H * diam (univ : Set M) :=
  gradient_diameter hf hH hb x

example :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : M → ℝ) (H : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ → 0 ≤ H →
      (∀ x (X Y : TangentSpace I₀ x), |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖) →
      ∀ x, ‖mvfderiv I₀ φ x‖ ≤ C*(1+H) :=
  trace_gradient (E:=E) (M:=M)

assert_no_sorry MAKH.TwoPoint.gradient_diameter
#print axioms MAKH.TwoPoint.gradient_diameter
assert_no_sorry MAKH.TwoPoint.trace_gradient
#print axioms MAKH.TwoPoint.trace_gradient
