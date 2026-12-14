module

import MAKH

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
open MAKH MAKH.TraceBootstrap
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


example (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) 1 F) (hs : solution n hw hχ φ F b)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ (extChartAt I₀ p).target ∧
    ∃ α D : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith D α (Jet.d2 (localPotential V φ p)) (ball a r) :=
  holder_solution hd hn hJ hw hχ hF hs p a ha

example (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ (r : ℝ) (α : ℝ≥0) (G : Data V V → ℝ),
      let u := localPotential V φ p
      let U := ball a r
      0 < r ∧ 0 < α ∧ α < 1 ∧ U ⊆ (extChartAt I₀ p).target ∧
      ContDiffOn ℝ 2 u U ∧ LocalHolder α U (fderiv ℝ (fderiv ℝ u)) ∧
      (∀ x ∈ U, G (state id u x) = 0) ∧
      (∀ x ∈ U, ContDiffAt ℝ ∞ G (state id u x)) ∧
      (∀ x ∈ U, Elliptic G (state id u x)) :=
  solution_data hd hn hJ hw hχ hF hs p a ha

example (hfirst : ∀ {m : ℕ} {α : ℝ≥0}, 0 < α → α < 1 →
      FirstStep (EuclideanSpace ℝ (Fin (m+1))) α)
    (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b) :
    ContMDiff I₀ 𝓘(ℝ) ∞ φ :=
  solution_smooth_of_first hfirst hd hn hJ hw hχ hF hs

example (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b) :
    ContMDiff I₀ 𝓘(ℝ) ∞ φ :=
  solution_smooth hd hn hJ hw hχ hF hs

example (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ f →
      ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ →
        solution n hw hw φ (fun p ↦ (t:ℝ)*f p) b → ContMDiff I₀ 𝓘(ℝ) ∞ φ :=
  path_smooth hd hn hJ hw
