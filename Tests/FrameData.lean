module
import MAKH

open MAKH MAKH.Frozen
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}


example (e : OrthonormalBasis d ℝ V) (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (p : M) (K T : ℝ) (ht : 0 < T) :
    ∃ (v : Fin n → V) (r η C c T₁ : ℝ),
    let U := closedBall (chartAt V p p) r
    let j := inFrame J p
    let D := fun z => entries (j z) (inFrameForm ωg p z) v
    let L := fun z => driftMatrix (j z) (fderiv ℝ j z) v
    let P := fun z => project (columns e (j z) v)
    let G := fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re
    0 < r ∧ 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < c ∧ 0 < T₁ ∧
    U ⊆ (extChartAt 𝓘(ℝ,V) p).target ∧
    Controlled D U C ∧ Controlled L U C ∧ Controlled P U C ∧ Controlled G U C ∧
    (∀ z ∈ U, (gram (columns e (j z) v)).map Complex.ofReal ∈ window d η) ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ x, |F x| ≤ K) →
    ∀ z ∈ U,
    let u := localPotential V φ p
    let A := D z + L z (fderiv ℝ u z) + P z (hessian e u z)
    TraceAtMost n (j z) (localForm j (inFrameForm ωg p) u z) (inFrameForm χ p z) T →
    A.PosDef ∧ c ≤ A.det.re ∧ A.trace.re ≤ T₁ ∧
      A.det.re = Real.exp (F ((extChartAt 𝓘(ℝ,V) p).symm z) + b - G z) :=
  MAKH.Frozen.local_data e hd hJ hw hχ p K T ht
