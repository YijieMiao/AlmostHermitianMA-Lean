module

import MAKH

noncomputable section

open Bundle Manifold Filter Topology
open MAKH.KahlerMass MAKH.AH
open scoped Manifold ContDiff
open MAKH MAKH.Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {J : E → E →L[ℝ] E} {z : E}

set_option maxHeartbeats 500000

example (hJ : DifferentiableAt ℝ J z)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X, J y (J y X) = -X)
    (hn : ∀ X Y, nijenhuis J z X Y = 0) (hu : ContDiffAt ℝ 2 u z) (X Y : E) :
    exterior (delBar J u) z X Y = mixed J (delBar J u) z X Y ∧
    exterior (del J u) z X Y = mixed J (del J u) z X Y ∧
    mixed J (del J u) z X Y = -mixed J (delBar J u) z X Y ∧
    (Chart.ddc J u z X Y : ℂ) = Complex.I *
      (mixed J (delBar J u) z X Y - mixed J (del J u) z X Y) ∧
    (Chart.ddc J u z X Y : ℂ) = 2 * Complex.I * mixed J (delBar J u) z X Y ∧
    (Chart.complexHessian J u z X Y : ℂ) = Complex.I * mixed J (delBar J u) z X Y :=
  MAKH.Dolbeault.integrable hJ hs hn hu X Y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {I : EndField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : IsComplexField I)
    (hatlas : ∀ p : M, ∃ (F : M → V) (j₀ : V →L[ℝ] V),
      Function.Injective (mvfderiv I₀ F p) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ 𝓘(ℝ,V) 2 F q ∧
        ∀ X, mvfderiv I₀ F q (I q X) = j₀ (mvfderiv I₀ F q X))
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (x : M) (X Y : E) :
    let j := inFrame I x
    let f := localPotential E φ x
    let y := chartAt E x x
    (Chart.ddc j f y X Y : ℂ) = 2 * Complex.I * mixed j (delBar j f) y X Y ∧
    (Chart.complexHessian j f y X Y : ℂ) = Complex.I * mixed j (delBar j f) y X Y :=
  complex_hessian_of_atlas hj hatlas hφ x X Y

