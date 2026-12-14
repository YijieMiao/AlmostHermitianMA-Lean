module

import MAKH

open Matrix Set Metric Filter Topology MAKH MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

example (e : d → V) (l L l' L' : ℝ) : ClassicalInteriorApprox e l L l' L' ↔
  (∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    Perron.IsSubsolution e G u → Perron.IsSupersolution e G u → SmoothApprox e G u →
    (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (F : Matrix d d ℝ → ℝ) (v : V → ℝ),
      UnitOperator l' L' F ∧
      (∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 v y ∧ F (hessian e v y) = 0) ∧
      (∀ y ∈ closedBall (0:V) (1/2), |u y - v y| ≤ ε)) := Iff.rfl

example (e : d → V) {l L : ℝ} {F : Matrix d d ℝ → ℝ}
    (hF : UnitOperator l L F) {v : V → ℝ}
    (hv : ∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 v y ∧ F (hessian e v y) = 0)
    (hb : ∀ y ∈ closedBall (0:V) (1/2), |v y| ≤ 2) :
    let w := (1/2:ℝ) • (fun y : V => v ((1/2:ℝ) • y))
    let G := fun M : Matrix d d ℝ => F ((8:ℝ) • M) / 8
    UnitOperator l L G ∧ (∀ y ∈ closedBall (0:V) 1, |w y| ≤ 1) ∧
    (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y ∧ G (hessian e w y) = 0) :=
  half_rescale e hF hv hb

example (e : OrthonormalBasis d ℝ V)
    {l L l' L' D ν : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hek : EKOnUnit e l' L' D ν)
    (ha : ClassicalInteriorApprox e l L l' L') :
    ∃ τ β : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < β ∧ Perron.Smooth.Flatness e l L τ β :=
  flatness_of_classical_approx e hD hν hek ha
