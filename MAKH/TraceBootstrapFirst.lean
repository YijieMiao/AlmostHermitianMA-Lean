module

public import MAKH.TraceBootstrapTransfer
public import MAKH.TraceBootstrapData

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

/-- The first step of linear regularity in Euclidean space suffices
for smoothness of every classical solution on the actual manifold. -/
theorem solution_smooth_of_first (hfirst : ∀ {m : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
      FirstStep (EuclideanSpace ℝ (Fin (m+1))) α)
    (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b) :
    ContMDiff I₀ 𝓘(ℝ) ∞ φ := by
  let T := (stdOrthonormalBasis ℝ V).repr.symm
  intro p
  obtain ⟨r,α,G,hr,hα,hα₁,_,hu,hh,hz,hsm,he⟩ :=
    solution_data hd hn hJ hw hχ hF hs p (extChartAt I₀ p p) (mem_extChartAt_target _)
  have h₁ : FirstStep (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) α := by
    rw [hd,show 2*n = (2*n-1)+1 by omega]
    exact hfirst hα hα₁
  have h := smooth_by_transfer T hα hα₁ h₁ isOpen_ball _ _ hu hh hz hsm he
  rw [contMDiffAt_iff_source,show Set.range I₀ = Set.univ by simp,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  exact isOpen_ball.contDiffOn_iff.mp h (mem_ball_self hr)

end MAKH.TraceBootstrap
