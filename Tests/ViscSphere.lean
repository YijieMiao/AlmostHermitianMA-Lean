module
import MAKH
import Mathlib.Util.AssertNoSorry

open Matrix Set Metric MAKH MAKH.Frozen MAKH.Perron

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

-- MA lines 1831–1851. The four components use one pair of constants
-- in every comparison problem, including amplitude zero.
example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ w : E → ℝ, ContinuousOn w (sphere 0 1) →
    ∃ v : E → ℝ, ContinuousOn v (closedBall 0 1) ∧ (∀ y, ‖y‖ = 1 → w y = v y) ∧
      (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) ∧
      ∀ a : ℝ, 0 ≤ a → (∀ y, ‖y‖ = 1 → |w y| ≤ a) →
        (∀ y ∈ closedBall (0:E) 1, |v y| ≤ a) ∧
        ∀ y ∈ ball (0:E) (1/2), |v y| ≤ C*a ∧ ‖fderiv ℝ v y‖ ≤ C*a ∧
          ‖Jet.d2 v y‖ ≤ C*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 v y - Jet.d2 v z‖ ≤ C*a * ‖y-z‖^ν := by
  obtain ⟨C,ν,hC,hν,h⟩ := sphere_ek (d:=d) hl hL
  refine ⟨C,ν,hC,hν,?_⟩
  intro G hG w hw
  obtain ⟨v,hc,hb,he,_,hk⟩ := h G hG w hw
  exact ⟨v,hc,hb,he,hk⟩

assert_no_sorry MAKH.Frozen.sphere_ek
#print axioms MAKH.Frozen.sphere_ek
