module

public import MAKH.TraceBootstrapFirst
public import MAKH.DifferenceFirstStep

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
namespace MAKH.TraceBootstrap
open MAKH.Frozen

variable {V : Type} {d ι : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

open Bundle MAKH.Boot MAKH.AH MAKH.Strong MAKH.Intrinsic
open scoped Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)

/-- Smooth regularity for every C² solution of the actual MA equation
with smooth data. No quantitative bound on the solution is required. -/
theorem solution_smooth (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b) :
    ContMDiff I₀ 𝓘(ℝ) ∞ φ :=
  solution_smooth_of_first (fun hα hα₁ ↦ first_step hα hα₁) hd hn hJ hw hχ hF hs

/-- The regularity premise in the second-order version of the CTW path. -/
theorem path_smooth (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ := by
  intro f hf t φ b _ hs
  exact solution_smooth hd hn hJ hw hw (contMDiff_const.mul hf) hs

end MAKH.TraceBootstrap
