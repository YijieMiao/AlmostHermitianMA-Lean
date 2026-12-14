module

import MAKH

open MAKH MAKH.Frozen Metric Filter Topology Set
open scoped ContDiff

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example (hl : 0 < l) (hL : l ≤ L) {G : Matrix d d ℝ → ℝ} {u : E → ℝ}
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1)) (hs : Perron.IsSubsolution e G u) :
    ∃ U : ℕ → E → ℝ, (∀ n, ContDiff ℝ 2 (U n)) ∧
      (∀ x ∈ ball (0:E) (1/8), Tendsto (fun n => U n x) atTop (𝓝 (u x))) ∧
      (∀ n, ∀ x ∈ ball (0:E) (1/8), 0 ≤ G (hessian e (U n) x)) ∧
      ∀ x ∈ ball (0:E) (1/8), ∀ v : E, ‖v‖ = 1 → ∀ r m : ℝ, 0 < r → r ≤ 1/8 →
        (∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r, (t^2)⁻¹ * (u (y+t • v)+u (y-t • v)-2*u y) ≤ m) →
        ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ ball x (r/2), Jet.d2 (U n) y v v ≤ m :=
  MAKH.Regularize.lift hl hL hG hc hs

