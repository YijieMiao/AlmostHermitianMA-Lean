module

import MAKH

open MAKH.Frozen MAKH Set Metric

variable {d : Type*} [Fintype d]
local notation "E" => EuclideanSpace ℝ d

-- Real C² interpolation on an arbitrary interior ball.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℝ} {x : V} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hu : ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball x s, |u z| ≤ 1)
    (ho : ∀ z ∈ ball x s, ‖Jet.d2 u z - Jet.d2 u x‖ ≤ M) :
    ‖Jet.d2 u x‖ ≤ 128 * (1/s^2 + M) :=
  interior_interpolation hs hM hu hv ho

-- Constant precedes the solution; neither a Hessian bound nor a
-- boundary regularity hypothesis is supplied in the test.
example {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {u : E → ℝ}, (∀ y ∈ closedBall (0:E) 1, |u y| ≤ 1) →
      (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x) →
      (∀ (x : E) (R M : ℝ), 0 < R → 0 ≤ M →
        closedBall x (2*R) ⊆ ball 0 1 → (∀ y ∈ closedBall x R, ‖Jet.d2 u y‖ ≤ M) →
        ∀ y ∈ closedBall x R, ‖Jet.d2 u y - Jet.d2 u x‖ ≤ D*M*(‖y-x‖/R)^ν) →
      ‖Jet.d2 u 0‖ ≤ C ∧
      ∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 u y - Jet.d2 u 0‖ ≤ C*‖y‖^ν :=
  ek_weighted hD hν

-- Compactness and absorption work on any finite-dimensional real normed space.
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : V → ℝ}

example (hu : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 u z) :
    ∃ x ∈ closedBall (0:V) (3/4),
      ∀ z ∈ closedBall (0:V) (3/4),
        (3/4 - ‖z‖)^2 * ‖Jet.d2 u z‖ ≤ (3/4 - ‖x‖)^2 * ‖Jet.d2 u x‖ :=
  weighted_peak hu

example {D ν t : ℝ} (hD : 0 < D) (hν : 0 < ν)
    (ht : 0 < t) (ht' : t < 1) (hsmall : 512 * D * t^ν ≤ 1/2)
    (hv : ∀ y ∈ closedBall (0:V) 1, |u y| ≤ 1)
    (hu : ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x)
    (hlocal : ∀ (x : V) (R M : ℝ), 0 < R → 0 ≤ M →
      closedBall x (2*R) ⊆ ball 0 1 → (∀ y ∈ closedBall x R, ‖Jet.d2 u y‖ ≤ M) →
      ∀ y ∈ closedBall x R, ‖Jet.d2 u y - Jet.d2 u x‖ ≤ D*M*(‖y-x‖/R)^ν) :
    ∀ y ∈ closedBall (0:V) (1/2), ‖Jet.d2 u y‖ ≤ 16384/t^2 :=
  weighted_interpolation hD hν ht ht' hsmall hv hu hlocal

end
