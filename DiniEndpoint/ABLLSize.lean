module
public import DiniEndpoint.ABDetLiftScalar
public import DiniEndpoint.ABAUXRegime

/-! The uniform size of the comparison parameter is independent of the disk scale. -/

@[expose] public section
noncomputable section
namespace MAKH.AB.Auxiliary

def horizontalSize (n : ℕ) (A C H B D G R R₀ C₀ : ℝ) : ℝ :=
  max (2*(1+G+R₀)) (max R (max (5*B+3*D) ((1+gradCost B D)*
    max (DiagonalGauge.penaltyConstant n (R+R₀) C₀ A (H+Real.exp (2*A*C))) 0)))

end MAKH.AB.Auxiliary
