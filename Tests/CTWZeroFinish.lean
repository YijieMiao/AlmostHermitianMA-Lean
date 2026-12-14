module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] {u : X → ℝ} {C A α L c : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example {t d : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≤ d) :
    Real.log (1+d) * t ≤ d * Real.log (1+t) :=
  depth_chord hd ht ht'

example (hu : Continuous u) (hn : ∀ y, u y ≤ 0)
    (hα : 0 < α) (hC : 0 < C) (hm : α ≤ ν.real {y | |u y| ≤ A})
    (hi : (∫ x, |Real.log (1-u x)-c| ∂ν) ≤ C) : c ≤ A + C/α :=
  center_bound ν hu hn hα hC hm hi

example (φ : C(X,ℝ)) (hn : ∀ y, φ y ≤ 0)
    (hd : 0 < ‖φ‖) {D : ℝ} (hD : 0 < D)
    (habp : ‖φ‖ ≤ D * ∫ y, |φ y| ∂ν)
    (hi : (∫ x, Real.log (1-φ x) ∂ν) ≤ L) : ‖φ‖ ≤ Real.exp (D*L) :=
  depth_of_logarithm ν φ hn hd hD habp hi

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hlog : ∃ c : (M → ℝ) → ℝ, ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∫ x, |Real.log (1-u x)-c u| ∂atlasMeasure μ W) ≤ C)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 :=
  c0_of_log_center μ hd hJ hw hχ hlog K

end MAKH.Abp
end
