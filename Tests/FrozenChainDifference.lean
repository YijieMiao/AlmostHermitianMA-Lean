module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (h y : V) : y ∈ translatedDomain h ↔
    h+y ∈ ball (0:V) 1 ∧ -h+y ∈ ball (0:V) 1 := Iff.rfl

example (h : V) : IsOpen (translatedDomain h) :=
  translatedDomain_open h

example (e : d → V) {G : Matrix d d ℝ → ℝ}
    (hc : ConcaveOn ℝ univ G) {u : V → ℝ} (hu : SmoothApprox e G u)
    (h : V) (K : Set V) (hk : K ⊆ translatedDomain h) (ht : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : V → ℝ, ∀ y ∈ K, ContDiffAt ℝ 2 w y ∧ 0 ≤ G (hessian e w y) ∧
      |w y - (u (h+y) + u (-h+y))/2| < ε :=
  translated_average e hc hu h K hk ht ε hε

variable [FiniteDimensional ℝ V]

example (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u : V → ℝ} (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : SmoothApprox e G u)
    (h : V) {a : ℝ} (hpos : 0 < a) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1) (hminus : x-h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax ((fun y => a*(u (y+h) + u (y-h) - 2*u y)) - q) x) :
    PucciUpper l L (hessian e q x) :=
  pucci_second_difference e hl hG hu ht ha h hpos hx hplus hminus q hq hm

example (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u : V → ℝ} (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : SmoothApprox e G u)
    (h : V) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x) :
    (IsLocalMax ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (hessian e q x)) ∧
    (IsLocalMin ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (-hessian e q x)) :=
  pucci_first_difference e hl hG hu ht ha h hx hplus q hq
