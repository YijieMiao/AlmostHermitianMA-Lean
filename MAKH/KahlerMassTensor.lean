module

public import MAKH.KahlerMassDC

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 250000


open Chart

/-- Coordinate Nijenhuis tensor on constant coordinate vector fields.
The sign convention is [JX,JY] - J[JX,Y] - J[X,JY] - [X,Y]. -/
def nijenhuis (I : E → E →L[ℝ] E) (x X Y : E) : E :=
  fderiv ℝ I x (I x X) Y - fderiv ℝ I x (I x Y) X -
    I x (fderiv ℝ I x X Y - fderiv ℝ I x Y X)

/-- The integrability tensor vanishes, checked in the chart centered at
each point. This permits non-holomorphic coordinate choices. -/
def NijenhuisZero (J : EndField E M) : Prop :=
  ∀ (x : M) (X Y : E), nijenhuis (inFrame J x) (chartAt E x x) X Y = 0

end MAKH.KahlerMass
