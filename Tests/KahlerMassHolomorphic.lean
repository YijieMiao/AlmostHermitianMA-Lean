module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic MAKH.Chart
open scoped ContDiff Manifold Topology

open MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {J : EndField E M}

local notation "I₀" => 𝓘(ℝ,E)

example (hj : IsComplexField J)
    (h : ∀ p : M, ∃ (F : E → V) (j₀ : V →L[ℝ] V),
      ContDiffAt ℝ 2 F (chartAt E p p) ∧
      Function.Injective (fderiv ℝ F (chartAt E p p)) ∧
      ∀ᶠ z in 𝓝 (chartAt E p p), ∀ X,
        fderiv ℝ F z (inFrame J p z X) = j₀ (fderiv ℝ F z X)) :
    NijenhuisZero J :=
  MAKH.KahlerMass.nijenhuis_zero_of_holomorphic hj h

example
    (h : ∀ p : M, ∀ z ∈ (extChartAt I₀ p).target,
      ∃ j₀, ∀ᶠ y in 𝓝 z, inFrame J p y = j₀) : NijenhuisZero J :=
  MAKH.KahlerMass.nijenhuis_zero_of_constant h

section

variable [IsManifold 𝓘(ℝ,E) ∞ M]

example (hj : IsComplexField J)
    (h : ∀ p : M, ∃ (F : M → V) (j₀ : V →L[ℝ] V),
      Function.Injective (mvfderiv I₀ F p) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ 𝓘(ℝ,V) 2 F q ∧
        ∀ X, mvfderiv I₀ F q (J q X) = j₀ (mvfderiv I₀ F q X)) :
    NijenhuisZero J :=
  MAKH.KahlerMass.nijenhuis_zero_of_atlas hj h

end

assert_no_sorry MAKH.KahlerMass.intertwining_derivative
#print axioms MAKH.KahlerMass.intertwining_derivative
assert_no_sorry MAKH.KahlerMass.nijenhuis_vanish
#print axioms MAKH.KahlerMass.nijenhuis_vanish
assert_no_sorry MAKH.KahlerMass.nijenhuis_zero_of_holomorphic
#print axioms MAKH.KahlerMass.nijenhuis_zero_of_holomorphic
assert_no_sorry MAKH.KahlerMass.nijenhuis_zero_of_constant
#print axioms MAKH.KahlerMass.nijenhuis_zero_of_constant
assert_no_sorry MAKH.KahlerMass.nijenhuis_zero_of_atlas
#print axioms MAKH.KahlerMass.nijenhuis_zero_of_atlas
