module

import MAKH

open Matrix Set Metric Filter Topology MAKH MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

example (e : d → V) (l L l' L' : ℝ) : ApproximateDirichlet e l L l' L' ↔
  (∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ w : V → ℝ, ContinuousOn w (closedBall 0 1) →
    (∀ y, ‖y‖ = 1 → |w y| ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (F : Matrix d d ℝ → ℝ) (v : V → ℝ),
      UnitOperator l' L' F ∧ ContinuousOn v (closedBall 0 1) ∧
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧
        F (hessian e v y) = 0 ∧ |G (hessian e v y)| ≤ ε) ∧
      (∀ y, ‖y‖ = 1 → |w y-v y| ≤ ε)) := Iff.rfl

variable [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d]

example (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {w v : V → ℝ} (hw : ContinuousOn w (closedBall 0 1))
    (hs : Perron.IsSubsolution e G w) (ht : Perron.IsSupersolution e G w)
    (hv : ContinuousOn v (closedBall 0 1))
    (hd : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    {δ D : ℝ} (hD : 0 ≤ D)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e v y)| ≤ 2 * D * l * Fintype.card d)
    (hb : ∀ y, ‖y‖ = 1 → |w y-v y| ≤ δ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |w x - v x| ≤ δ + D * (1-‖x‖^2) :=
  residual_comparison e hl hG hw hs ht hv hd hD hr hb x hx

example (e : OrthonormalBasis d ℝ V)
    {l L l' L' : ℝ} (hl : 0 < l) (ha : ApproximateDirichlet e l L l' L') :
    ClassicalInteriorApprox e l L l' L' :=
  interior_of_approximate_dirichlet e hl ha
