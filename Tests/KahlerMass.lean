module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 400000

/-- The exact form has degree 2m+2. Neither a field equation nor
positivity of the deformed form is needed for exactness. -/
example (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hcl : mextDeriv (background ωg) = 0) (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (m : ℕ) :
    ((perturb hj hw hc).wedgePow (m+1)).1 - ((back hw).wedgePow (m+1)).1 =
      (1/2:ℝ) • mextDeriv (primitive (perturb hj hw hc) (back hw) (differential hj hc) m).1 :=
  exact_difference hj hw hcl hc m

variable [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
  (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) M]
  [CompactSpace M] [ConnectedSpace M] {n : ℕ} {F : M → ℝ} {b : ℝ}

/-- The first test supplies no mass normalization. -/
example (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : mextDeriv (background ωg) = 0) (hf : Continuous F) (hs : solution n hw hw φ F b) :
    integralTopForm (orientation hd hj hw)
      (fun x => (background ωg x + (1/2:ℝ) • mextDeriv (dC J φ) x).wedgePow n) =
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 :=
  top_power_classical hd hn hj hi hw hg hcl hf hs

/-- The second test spells out the actual top-form mass constraint. -/
example (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hi : NijenhuisZero J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : mextDeriv (background ωg) = 0) (hf : Continuous F) (hs : solution n hw hw φ F b)
    (hm : integralTopForm (orientation hd hj hw)
      (fun x => Real.exp (F x) • ((back hw).wedgePow n).1 x) =
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1) : b = 0 :=
  b_eq_zero hd hn hj hi hw hg hcl hf hs hm

end MAKH.KahlerMass

assert_no_sorry MAKH.KahlerMass.nijenhuis
#print axioms MAKH.KahlerMass.nijenhuis
assert_no_sorry MAKH.KahlerMass.NijenhuisZero
#print axioms MAKH.KahlerMass.NijenhuisZero
assert_no_sorry MAKH.KahlerMass.dC
#print axioms MAKH.KahlerMass.dC
assert_no_sorry MAKH.KahlerMass.dC_chart
#print axioms MAKH.KahlerMass.dC_chart
assert_no_sorry MAKH.KahlerMass.dC_smooth
#print axioms MAKH.KahlerMass.dC_smooth
assert_no_sorry MAKH.KahlerMass.ddC_chart
#print axioms MAKH.KahlerMass.ddC_chart
assert_no_sorry MAKH.KahlerMass.alternating
#print axioms MAKH.KahlerMass.alternating
assert_no_sorry MAKH.KahlerMass.alternating_apply
#print axioms MAKH.KahlerMass.alternating_apply
assert_no_sorry MAKH.KahlerMass.alternating_smooth
#print axioms MAKH.KahlerMass.alternating_smooth
assert_no_sorry MAKH.KahlerMass.background
#print axioms MAKH.KahlerMass.background
assert_no_sorry MAKH.KahlerMass.background_chart
#print axioms MAKH.KahlerMass.background_chart
assert_no_sorry MAKH.KahlerMass.background_smooth
#print axioms MAKH.KahlerMass.background_smooth
assert_no_sorry MAKH.KahlerMass.background_at_center
#print axioms MAKH.KahlerMass.background_at_center
assert_no_sorry MAKH.KahlerMass.Closed
#print axioms MAKH.KahlerMass.Closed
assert_no_sorry MAKH.KahlerMass.deformed
#print axioms MAKH.KahlerMass.deformed
assert_no_sorry MAKH.KahlerMass.derivative_J_square
#print axioms MAKH.KahlerMass.derivative_J_square
assert_no_sorry MAKH.KahlerMass.ddc_invariant
#print axioms MAKH.KahlerMass.ddc_invariant
assert_no_sorry MAKH.KahlerMass.deformed_apply
#print axioms MAKH.KahlerMass.deformed_apply
assert_no_sorry MAKH.KahlerMass.d_squared
#print axioms MAKH.KahlerMass.d_squared
assert_no_sorry MAKH.KahlerMass.wedgePow_first
#print axioms MAKH.KahlerMass.wedgePow_first
assert_no_sorry MAKH.KahlerMass.primitive
#print axioms MAKH.KahlerMass.primitive
assert_no_sorry MAKH.KahlerMass.wedge_closed_right
#print axioms MAKH.KahlerMass.wedge_closed_right
assert_no_sorry MAKH.KahlerMass.closed_power
#print axioms MAKH.KahlerMass.closed_power
assert_no_sorry MAKH.KahlerMass.wedge_closed_left
#print axioms MAKH.KahlerMass.wedge_closed_left
assert_no_sorry MAKH.KahlerMass.transgression
#print axioms MAKH.KahlerMass.transgression
assert_no_sorry MAKH.KahlerMass.back
#print axioms MAKH.KahlerMass.back
assert_no_sorry MAKH.KahlerMass.differential
#print axioms MAKH.KahlerMass.differential
assert_no_sorry MAKH.KahlerMass.perturb
#print axioms MAKH.KahlerMass.perturb
assert_no_sorry MAKH.KahlerMass.perturb_coe
#print axioms MAKH.KahlerMass.perturb_coe
assert_no_sorry MAKH.KahlerMass.back_closed
#print axioms MAKH.KahlerMass.back_closed
assert_no_sorry MAKH.KahlerMass.perturb_closed
#print axioms MAKH.KahlerMass.perturb_closed
assert_no_sorry MAKH.KahlerMass.perturb_sub
#print axioms MAKH.KahlerMass.perturb_sub
assert_no_sorry MAKH.KahlerMass.exact_difference
#print axioms MAKH.KahlerMass.exact_difference
assert_no_sorry MAKH.KahlerMass.solution_power
#print axioms MAKH.KahlerMass.solution_power
assert_no_sorry MAKH.KahlerMass.volume_nonzero
#print axioms MAKH.KahlerMass.volume_nonzero
assert_no_sorry MAKH.KahlerMass.orientation
#print axioms MAKH.KahlerMass.orientation
assert_no_sorry MAKH.KahlerMass.oriented
#print axioms MAKH.KahlerMass.oriented
assert_no_sorry MAKH.KahlerMass.integral_transgression
#print axioms MAKH.KahlerMass.integral_transgression
assert_no_sorry MAKH.KahlerMass.mass
#print axioms MAKH.KahlerMass.mass
assert_no_sorry MAKH.KahlerMass.Balanced
#print axioms MAKH.KahlerMass.Balanced
assert_no_sorry MAKH.KahlerMass.mass_shift
#print axioms MAKH.KahlerMass.mass_shift
assert_no_sorry MAKH.KahlerMass.mass_smooth_solution
#print axioms MAKH.KahlerMass.mass_smooth_solution
assert_no_sorry MAKH.KahlerMass.mass_strict_mono
#print axioms MAKH.KahlerMass.mass_strict_mono
assert_no_sorry MAKH.KahlerMass.mass_sandwich
#print axioms MAKH.KahlerMass.mass_sandwich
assert_no_sorry MAKH.KahlerMass.mass_classical
#print axioms MAKH.KahlerMass.mass_classical
assert_no_sorry MAKH.KahlerMass.top_power_classical
#print axioms MAKH.KahlerMass.top_power_classical
assert_no_sorry MAKH.KahlerMass.b_eq_zero
#print axioms MAKH.KahlerMass.b_eq_zero

