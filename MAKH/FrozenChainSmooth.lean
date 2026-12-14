module

public import MAKH.PerronScale
public import MAKH.PerronStability
public import MAKH.FrozenChainPoint

@[expose] public section

open Matrix Metric Set Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Uniform approximation on compact subsets by smooth classical subsolutions.
The centre function itself need not have any prescribed derivatives. -/
def SmoothApprox (e : d → V) (G : Matrix d d ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ K : Set V, K ⊆ ball (0:V) 1 → IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ w : V → ℝ, ∀ x ∈ K, ContDiffAt ℝ 2 w x ∧ 0 ≤ G (hessian e w x) ∧ |w x - u x| < ε

end MAKH.Frozen
