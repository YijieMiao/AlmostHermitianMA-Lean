module

import MAKH
import Mathlib.Util.AssertNoSorry

open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.PowerGauge

variable {K α γ β r R : ℝ}

example (hg : 0 < γ) (hr : r ∈ Ioo 0 1) :
    r * deriv (fun t : ℝ => γ * t^γ / (1-t^γ)) r = γ^2*r^γ/(1-r^γ)^2 :=
  theta_derivative hg hr

example (hK : 0 ≤ K) (ha : α ∈ Ioo 0 1) (hR : R ∈ Ioc 0 1) :
    let Ω := fun t : ℝ => K*t^α
    let γ := α/4
    let θ := fun t : ℝ => γ * t^γ / (1-t^γ)
    let I := fun r : ℝ => ∫ t in (0:ℝ)..r, θ t/t
    IntegrableOn (fun t => (Ω t + √t)/t) (Ioc 0 R) ∧
    IntegrableOn (fun t => √(Ω t+t)/t) (Ioc 0 R) ∧
    (fun t => Ω t + √t) =o[𝓝[>] 0] θ ∧ (fun t => √(Ω t+t)) =o[𝓝[>] 0] θ ∧
    ContDiffOn ℝ ∞ θ (Ioo 0 1) ∧ MonotoneOn θ (Ioo 0 1) ∧
    (∀ t ∈ Ioo 0 1, 0 < θ t) ∧ IntegrableOn (fun t => θ t/t) (Ioc 0 (R/2)) ∧
    Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ r in 𝓝[>] 0, √r ≤ I r) ∧
    ∀ r ∈ Ioo 0 1, I r = -Real.log (1-r^γ) ∧
      ∀ j : ℕ, r^j * Real.exp (-I r) = r^j * (1-r^γ) ∧
        let ψ := fun t : ℝ => t^j * (1-t^γ)
        let p := fun t => t * deriv ψ t / ψ t
        0 < ψ r ∧ p r = (j:ℝ) - θ r ∧
        r^2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
        r * deriv p r ≤ 0 :=
  power_lemma hK ha hR

end MAKH.PowerGauge

assert_no_sorry MAKH.PowerGauge.theta
#print axioms MAKH.PowerGauge.theta
assert_no_sorry MAKH.PowerGauge.psi
#print axioms MAKH.PowerGauge.psi
assert_no_sorry MAKH.PowerGauge.theta_pos
#print axioms MAKH.PowerGauge.theta_pos
assert_no_sorry MAKH.PowerGauge.theta_increasing
#print axioms MAKH.PowerGauge.theta_increasing
assert_no_sorry MAKH.PowerGauge.theta_smooth
#print axioms MAKH.PowerGauge.theta_smooth
assert_no_sorry MAKH.PowerGauge.theta_dini
#print axioms MAKH.PowerGauge.theta_dini
assert_no_sorry MAKH.PowerGauge.theta_derivative
#print axioms MAKH.PowerGauge.theta_derivative
assert_no_sorry MAKH.PowerGauge.theta_derivative_limit
#print axioms MAKH.PowerGauge.theta_derivative_limit
assert_no_sorry MAKH.PowerGauge.integral_theta
#print axioms MAKH.PowerGauge.integral_theta
assert_no_sorry MAKH.PowerGauge.gauge_psi
#print axioms MAKH.PowerGauge.gauge_psi
assert_no_sorry MAKH.PowerGauge.theta_absorb
#print axioms MAKH.PowerGauge.theta_absorb
assert_no_sorry MAKH.PowerGauge.both_inputs
#print axioms MAKH.PowerGauge.both_inputs
assert_no_sorry MAKH.PowerGauge.psi_pos
#print axioms MAKH.PowerGauge.psi_pos
assert_no_sorry MAKH.PowerGauge.psi_smooth
#print axioms MAKH.PowerGauge.psi_smooth
assert_no_sorry MAKH.PowerGauge.psi_pq
#print axioms MAKH.PowerGauge.psi_pq
assert_no_sorry MAKH.PowerGauge.power_lemma
#print axioms MAKH.PowerGauge.power_lemma
