module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (l L : ℝ) (G : Matrix d d ℝ → ℝ) :
    UnitOperator l L G ↔ G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
      ∀ Q N : Matrix d d ℝ, N.PosSemidef →
        l * N.trace ≤ G (Q + N) - G Q ∧ G (Q + N) - G Q ≤ L * N.trace := Iff.rfl

example (e : OrthonormalBasis d ℝ V) (l L : ℝ) :
    DirichletOnUnit e l L ↔
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ w : V → ℝ, ContinuousOn w (closedBall 0 1) →
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = v y) ∧
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) := Iff.rfl

example (e : OrthonormalBasis d ℝ V) (l L D ν : ℝ) :
    EKOnUnit e l L D ν ↔
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ v : V → ℝ, (∀ y ∈ closedBall (0:V) 1, |v y| ≤ 1) →
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) →
      ‖Jet.d2 v 0‖ ≤ D ∧
      (∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * ‖y‖^ν) := Iff.rfl

example (v : V → ℝ) (a : ℝ) (x : V) :
    Jet.d2 (a • v) x = a • Jet.d2 v x :=
  amplitude_hessian v a x

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ V) {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u P : V → ℝ) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hu : ContinuousOn u (closedBall 0 s)) (hp : ContinuousOn P (closedBall 0 s))
    (hb : ∀ x ∈ ball (0:V) s, |u x - P x| ≤ a * s^2) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → (u (s • y) - P (s • y)) / s^2 = v y) ∧
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y) ∧
      (∀ y ∈ ball (0:V) 1, op κ E W (hessian e P 0 + hessian e v y) =
        op κ E W (hessian e P 0)) ∧
      (∀ y ∈ closedBall (0:V) 1, |v y| ≤ a) ∧
      ‖Jet.d2 v 0‖ ≤ D*a ∧
      (∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D*a*‖y‖^ν) :=
  comparison_exists e hd hek E hκ h₁ hη hw u P hs ha hu hp hb
