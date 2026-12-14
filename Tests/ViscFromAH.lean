module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne
open MAKH.AH

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ F : M → ℝ} {b : ℝ}

example (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hs : solution n hw hχ φ F b) : viscosity n hw hχ φ F b :=
  solution_viscosity hd hj hs
end

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 480000


example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    {R : ℝ} {Ω : ℝ → ℝ} {F : M → ℝ}
    (hm : IsDataModulus F Ω R) (hi : DiniAt Ω R (1/2)) :
    (∀ u b, viscosity n hw hχ u F b ↔ solution n hw hχ u F b) ∧
    ∃! w : (M → ℝ) × ℝ, viscosity n hw hχ w.1 F w.2 :=
  root_dini_viscosity hd hn hj hw hχ hg hm hi

end MAKH.PaperOne

assert_no_sorry MAKH.AH.testMatrix_mono_at_max
#print axioms MAKH.AH.testMatrix_mono_at_max
assert_no_sorry MAKH.AH.solution_viscosity
#print axioms MAKH.AH.solution_viscosity
assert_no_sorry MAKH.AH.viscosity_iff_solution_of_exists
#print axioms MAKH.AH.viscosity_iff_solution_of_exists
assert_no_sorry MAKH.PaperOne.root_dini_viscosity
#print axioms MAKH.PaperOne.root_dini_viscosity
