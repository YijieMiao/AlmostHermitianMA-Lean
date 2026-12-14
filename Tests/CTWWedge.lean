module

import MAKH

open ExteriorAlgebra Module Filter
open scoped ContDiff

open MAKH MAKH.CTW

open Intrinsic Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X) :
    realWedge A ha = ∑ i, ∑ j, (A (b i) (b j) / 2) •
      (ExteriorAlgebra.ι ℝ (b.coord i) * ExteriorAlgebra.ι ℝ (b.coord j)) :=
  realWedge_expansion b A ha

example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {m : ℕ∞ω} (A : X → Tensor E)
    (ha : ∀ y u v, A y u v = -A y v u)
    (hc : ∀ u v, ContDiffAt ℝ m (fun y => A y u v) x) (k : ℕ)
    (L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ) :
    ContDiffAt ℝ m (fun y => L (realWedge (A y) (ha y) ^ k)) x :=
  contDiffAt_wedge_power A ha hc k L
