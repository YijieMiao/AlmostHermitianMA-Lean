module

import MAKH

open Bundle Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder

open MAKH MAKH.AH MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
  (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target)
  (q : E → ℝ) (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
  (hb : ∀ i, e (.inr i) = frameJ T (inFrame J p z) (e (.inl i)))

include hJ hw hz hb in
example : testCone J ωg p z q ↔
    (frameMatrix (inFrame J p z) (localForm (inFrame J p) (inFrameForm ωg p) q z) T e).PosSemidef :=
  testCone_iff_posSemidef hJ hw p hz q T e hb

variable [FiniteDimensional ℝ E]

include hJ hz hb in
example (r : ℝ) : testDensity n hw hχ p z q r ↔
    (frameMatrix (inFrame J p z) (localForm (inFrame J p) (inFrameForm ωg p) q z) T e).det =
      (r : ℂ) * (frameMatrix (inFrame J p z) (inFrameForm χ p z) T e).det :=
  testDensity_det_iff hJ hw hχ p hz q T e hb r

include hJ hz hb in
example (a : ℝ) : (∃ r, testDensity n hw hχ p z q r ∧ a ≤ r) ↔
    a * (frameMatrix (inFrame J p z) (inFrameForm χ p z) T e).det.re ≤
      (frameMatrix (inFrame J p z) (localForm (inFrame J p) (inFrameForm ωg p) q z) T e).det.re :=
  upper_test_det_iff hJ hw hχ p hz q T e hb a

include hJ hz hb in
example (a : ℝ) : (∃ r, testDensity n hw hχ p z q r ∧ r ≤ a) ↔
    (frameMatrix (inFrame J p z) (localForm (inFrame J p) (inFrameForm ωg p) q z) T e).det.re ≤
      a * (frameMatrix (inFrame J p z) (inFrameForm χ p z) T e).det.re :=
  lower_test_det_iff hJ hw hχ p hz q T e hb a

include hJ hz hb in
example {a : ℝ} (ha : 0 < a) (hcone : testCone J ωg p z q)
    (hd : ∃ r, testDensity n hw hχ p z q r ∧ a ≤ r) :
    (testMatrix J ωg p z q T e).PosDef :=
  upper_test_posDef hJ hw hχ p hz q T e hb ha hcone hd

include hJ in
example (hd : Module.finrank ℝ E = 2*n) (v F : M → ℝ) (c : ℝ) :
    viscosity n hw hχ v F c ↔
    Continuous v ∧ sSup (range v) = 0 ∧
      ∀ (x : M) (y : E), y ∈ (extChartAt 𝓘(ℝ,E) x).target →
        ∀ (U : E ≃L[ℝ] E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E),
          (∀ i, b (.inr i) = frameJ U (inFrame J x y) (b (.inl i))) →
        ∀ g : E → ℝ, ContDiffAt ℝ 2 g y →
          (IsLocalMax (localPotential E v x - g) y →
            (testMatrix J ωg x y g U b).PosSemidef ∧
            Real.exp (F ((extChartAt 𝓘(ℝ,E) x).symm y) + c) *
              (referenceMatrix J χ x y U b).det.re ≤ (testMatrix J ωg x y g U b).det.re) ∧
          (IsLocalMin (localPotential E v x - g) y →
            (testMatrix J ωg x y g U b).PosSemidef →
            (testMatrix J ωg x y g U b).det.re ≤
              Real.exp (F ((extChartAt 𝓘(ℝ,E) x).symm y) + c) *
                (referenceMatrix J χ x y U b).det.re) :=
  viscosity_iff_matrix hd hJ hw hχ v F c
