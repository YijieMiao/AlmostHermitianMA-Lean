module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (l L : ℝ) (H : Matrix d d ℝ) :
    PucciUpper l L H ↔ ∀ P N : Matrix d d ℝ, P.PosSemidef → N.PosSemidef → H = P-N →
      0 ≤ L * P.trace - l * N.trace := Iff.rfl

variable [FiniteDimensional ℝ V]

example (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u v q : V → ℝ} {x : V} (hx : x ∈ ball (0:V) 1)
    (hu : ContinuousOn u (ball 0 1)) (ht : Perron.IsSupersolution e G u)
    {S : Set V} (hs : S ∈ 𝓝 x)
    (hv : ∀ K : Set V, K ⊆ S → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ w : V → ℝ, ∀ y ∈ K, ContDiffAt ℝ 2 w y ∧ 0 ≤ G (hessian e w y) ∧ |w y - v y| < ε)
    (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMax (v-u-q) x) :
    PucciUpper l L (hessian e q x) :=
  pucci_difference e hl hG hx hu ht hs hv hq hm

example {l L : ℝ} {A : Matrix d d ℝ} (hp : PucciUpper l L A)
    {a : ℝ} (ha : 0 < a) : PucciUpper l L (a • A) :=
  hp.smul ha
