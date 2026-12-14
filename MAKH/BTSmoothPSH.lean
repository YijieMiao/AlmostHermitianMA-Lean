module

public import MAKH.JetTaylor

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth plurisubharmonicity for a fixed complex structure in a
holomorphic coordinate chart, after adding the background potential.
Smoothness is taken in the full neighbourhood of each point. -/
def SmoothPSH (J : E →L[ℝ] E) (f : E → ℝ) (K : Set E) : Prop :=
  ∀ y ∈ K, ContDiffAt ℝ ∞ f y ∧
    ∀ X : E, 0 ≤ Jet.d2 f y X X + Jet.d2 f y (J X) (J X)

end MAKH.BT
