module

public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

noncomputable section

namespace MAKH.Flat

/-- The period-one real circle. -/
abbrev Circle := AddCircle (1 : ℝ)

/-- The square elliptic curve as a pair of period-one real circles. -/
abbrev Two := Circle × Circle

/-- The quotient map from the real coordinate plane. -/
def wrap (x : ℝ × ℝ) : Two := (x.1, x.2)

/-- The periodic representative of a scalar function on the elliptic curve. -/
def lift2 (u : Two → ℝ) : ℝ × ℝ → ℝ := u ∘ wrap

end MAKH.Flat
