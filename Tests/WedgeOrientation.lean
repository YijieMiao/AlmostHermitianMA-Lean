module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Module Filter Topology TauCeti
open scoped Manifold ContDiff
namespace MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M] {k : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

example {β : RoughForm I₀ M ℝ k}
    (h : IsSmoothForm I₀ 0 β) (hd : Module.finrank ℝ E = k) (hb : ∀ x, β x ≠ 0) :
    ∃ o : TauCeti.Manifold.Orientation I₀ M (Fin k), ∀ x : M,
      ∀ c : Module.Basis (Fin k) ℝ (TangentSpace I₀ x),
        c.orientation = o.orientationAt x → 0 < β x c :=
  MAKH.AH.exists_orientation h hd hb

assert_no_sorry MAKH.AH.exists_orientation
#print axioms MAKH.AH.exists_orientation

end MAKH.AH
