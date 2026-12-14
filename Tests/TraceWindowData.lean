module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Strong Bundle Filter Topology Metric Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator ComplexOrder MatrixOrder

section
variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] {n : ℕ}
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}


example (e : OrthonormalBasis d ℝ V) (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (p : M) (z₀ : V) (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ,V) p).target) (K T : ℝ) (ht : 0 < T) :
    ∃ (v : Fin n → V) (r η C c T₁ : ℝ),
    let U := closedBall z₀ r
    let j := inFrame J p
    let D := fun z => entries (j z) (inFrameForm ωg p z) v
    let L := fun z => driftMatrix (j z) (fderiv ℝ j z) v
    let P := fun z => project (columns e (j z) v)
    let G := fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re
    0 < r ∧ 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < c ∧ 0 < T₁ ∧
    U ⊆ (extChartAt 𝓘(ℝ,V) p).target ∧
    Controlled D U C ∧ Controlled L U C ∧ Controlled P U C ∧ Controlled G U C ∧
    (∀ z ∈ U, (gram (columns e (j z) v)).map Complex.ofReal ∈ window d η) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b → (∀ x, |F x| ≤ K) →
    TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
    ∀ z ∈ U,
    let u := localPotential V φ p
    let A := D z + L z (fderiv ℝ u z) + P z (hessian e u z)
    A.PosDef ∧ c ≤ A.det.re ∧ A.trace.re ≤ T₁ ∧
      A.det.re = Real.exp (F ((extChartAt 𝓘(ℝ,V) p).symm z) + b - G z) :=
  MAKH.Frozen.local_trace_data e hd hJ hw hχ p z₀ hz₀ K T ht

example (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
      EllipticWindow J ωg κ φ :=
  MAKH.Frozen.window_of_trace hd hJ hw hχ K T

example (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ →
      (⨆ x, τ x) ≤ T → EllipticWindow J ωg κ φ :=
  MAKH.Frozen.window_of_sup_trace hd hJ hw hχ K T

example (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K T : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ C ≥ L,
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
      ReferenceBounds J ωg χ C φ :=
  MAKH.Frozen.reference_of_trace hd hJ hw hχ K T

end

section
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]


example (p : M) (z₀ : E)
    (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    ∃ L : ℝ, 0 < L ∧ ∃ V ∈ 𝓝 z₀, ∀ u ∈ V, ∀ v ∈ V,
      dist ((extChartAt 𝓘(ℝ,E) p).symm u) ((extChartAt 𝓘(ℝ,E) p).symm v) ≤ L * dist u v :=
  MAKH.Frozen.local_chart_distance p z₀ hz₀

end

assert_no_sorry MAKH.Frozen.bounds_in_frame
#print axioms MAKH.Frozen.bounds_in_frame
assert_no_sorry MAKH.Frozen.trace_in_chart
#print axioms MAKH.Frozen.trace_in_chart
assert_no_sorry MAKH.Frozen.traceAtMost_of_density
#print axioms MAKH.Frozen.traceAtMost_of_density
assert_no_sorry MAKH.Frozen.trace_le_of_sup
#print axioms MAKH.Frozen.trace_le_of_sup
assert_no_sorry MAKH.Frozen.chart_equation_at
#print axioms MAKH.Frozen.chart_equation_at
assert_no_sorry MAKH.Frozen.chart_coefficients_at
#print axioms MAKH.Frozen.chart_coefficients_at
assert_no_sorry MAKH.Frozen.local_trace_data
#print axioms MAKH.Frozen.local_trace_data
assert_no_sorry MAKH.Frozen.local_chart_distance
#print axioms MAKH.Frozen.local_chart_distance
assert_no_sorry MAKH.Frozen.window_of_trace
#print axioms MAKH.Frozen.window_of_trace
assert_no_sorry MAKH.Frozen.window_of_sup_trace
#print axioms MAKH.Frozen.window_of_sup_trace
assert_no_sorry MAKH.Frozen.reference_of_trace
#print axioms MAKH.Frozen.reference_of_trace
