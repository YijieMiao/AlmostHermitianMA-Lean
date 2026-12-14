module

import MAKH

open Matrix Metric Set MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V d ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {s a : ℝ} (hs : 0 < s) (u P : V → ℝ) (p : V)
    (hu : ContinuousOn u (closedBall p s)) (hp : ContinuousOn P (closedBall p s))
    (ha : ∀ z ∈ ball p s, |u z - P z| ≤ a*s^2) (y : V) (hy : ‖y‖ ≤ 1) :
    |(u (p + s • y) - P (p + s • y)) / s^2| ≤ a :=
  boundary_amplitude hs u P p hu hp ha y hy

example {v : V → ℝ} (hv : ∀ y ∈ closedBall (0:V) 1, v y = 0)
    {x : V} (hx : x ∈ ball (0:V) 1) : Jet.d2 v x = 0 :=
  zero_hessian hv hx

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype ι] [DecidableEq ι]

example (e : OrthonormalBasis d ℝ Y) (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    {κ η : ℝ} (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (p : Y) (u P v : Y → ℝ) {s a : ℝ} (hs : 0 < s)
    (hu : ContinuousOn u (closedBall p s)) (hp : ContinuousOn P (closedBall p s))
    (ha : ∀ z ∈ ball p s, |u z - P z| ≤ a*s^2)
    (hv : ContinuousOn v (closedBall 0 1)) (hdv : ∀ y ∈ ball (0:Y) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → (u (p + s • y) - P (p + s • y)) / s^2 = v y)
    (he : ∀ y ∈ ball (0:Y) 1, op κ E W (hessian e P p + hessian e v y) =
      op κ E W (hessian e P p)) :
    (∀ y ∈ closedBall (0:Y) 1, |v y| ≤ a) ∧
    (a = 0 → (∀ y ∈ closedBall (0:Y) 1, v y = 0) ∧
      (∀ y ∈ ball (0:Y) 1, Jet.d2 v y = 0)) ∧
    (0 < a →
      let v' := a⁻¹ • v
      let H := hessian e P p
      let G := fun N => (op κ E W (H + a • N) - op κ E W H) / a
      (∀ y ∈ closedBall (0:Y) 1, |v' y| ≤ 1) ∧
      (∀ y ∈ ball (0:Y) 1, ContDiffAt ℝ 2 v' y ∧ G (hessian e v' y) = 0) ∧
      G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
      ∀ Q N : Matrix d d ℝ, N.PosSemidef →
        κ * (η / 2) * N.trace ≤ G (Q + N) - G Q ∧
        G (Q + N) - G Q ≤ κ⁻¹ * (η⁻¹ / 2) * N.trace) :=
  unit_problem e E hκ h₁ hη hw p u P v hs hu hp ha hv hdv hb he
