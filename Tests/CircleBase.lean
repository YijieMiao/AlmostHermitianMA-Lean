module

import MAKH

open MAKH.Flat

example : MAKH.Flat.Circle = AddCircle (1 : ℝ) := rfl

example : Two = (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := rfl

example (x : ℝ × ℝ) : wrap x = ((x.1 : MAKH.Flat.Circle), (x.2 : MAKH.Flat.Circle)) := rfl

example (f : Two → ℝ) : lift2 f = fun x => f (wrap x) := rfl
