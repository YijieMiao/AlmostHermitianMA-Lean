module

import MAKH
import Mathlib.Util.AssertNoSorry

open scoped ContDiff
open MAKH.BT
noncomputable section
open Metric Filter Topology Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {z : E} {R : ℝ} {u q : E → ℝ}

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hle : ∀ x ∈ closedBall z R, q x ≤ u x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), u x = q x) :
    (∫ x in closedBall z R, density J v u x) = (∫ x in closedBall z R, density J v q x) ∧
    (∫ x in closedBall z R, (u x - q x) * density J v q x) ≤
      (∫ x in closedBall z R, u x * density J v u x) -
      (∫ x in closedBall z R, q x * density J v q x) :=
  MAKH.BT.mass_energy hJ v hR hu hq hle he

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hlt : ∀ x ∈ sphere z R, u x < q x) :
    (∫ x in closedBall z R, (max (u x - q x) 0)^2 * density J v u x) ≤
      (∫ x in closedBall z R, (max (u x - q x) 0)^2 * density J v q x) :=
  MAKH.BT.smooth_comparison hJ v hR hu hq hlt

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) {a b : E → ℝ}
    (ha : SmoothPSH J a (closedBall z R)) (hb : SmoothPSH J b (closedBall z R))
    (hq : SmoothPSH J q (closedBall z R))
    (hle : ∀ x ∈ closedBall z R, b x ≤ a x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) :
    (∫ x in closedBall z R, q x * density J v b x) ≤
      (∫ x in closedBall z R, q x * density J v a x) :=
  MAKH.BT.mass_mono hJ v hR ha hb hq hle he

section

variable {ρ : E → ℝ} {K : Set E}

example (J : E →L[ℝ] E) (v : Fin n → E) (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x)
    (hρ : ContinuousOn ρ K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in K,
      ρ x * density J v (fun y => q y + s * (u y - q y)) x)
      (∫ x in K, ρ x * (lin (matrix J v (fun y => q y + t * (u y - q y)) x)
        (matrix J v u x - matrix J v q x)).re) t :=
  MAKH.BT.weighted_deriv J v hK hu hq hρ t

end

assert_no_sorry MAKH.BT.matrix_sub
#print axioms MAKH.BT.matrix_sub
assert_no_sorry MAKH.BT.matrix_smul
#print axioms MAKH.BT.matrix_smul
assert_no_sorry MAKH.BT.matrix_path
#print axioms MAKH.BT.matrix_path
assert_no_sorry MAKH.BT.matrix_contDiffAt
#print axioms MAKH.BT.matrix_contDiffAt
assert_no_sorry MAKH.BT.matrix_continuousOn
#print axioms MAKH.BT.matrix_continuousOn
assert_no_sorry MAKH.BT.compact_deriv
#print axioms MAKH.BT.compact_deriv
assert_no_sorry MAKH.BT.endpoint_mono
#print axioms MAKH.BT.endpoint_mono
assert_no_sorry MAKH.BT.endpoint_anti
#print axioms MAKH.BT.endpoint_anti
assert_no_sorry MAKH.BT.lin_joint
#print axioms MAKH.BT.lin_joint
assert_no_sorry MAKH.BT.det_path_deriv
#print axioms MAKH.BT.det_path_deriv
assert_no_sorry MAKH.BT.matrix_weighted_deriv
#print axioms MAKH.BT.matrix_weighted_deriv
assert_no_sorry MAKH.BT.weighted_deriv
#print axioms MAKH.BT.weighted_deriv
assert_no_sorry MAKH.BT.weighted_mono
#print axioms MAKH.BT.weighted_mono
assert_no_sorry MAKH.BT.weighted_anti
#print axioms MAKH.BT.weighted_anti
assert_no_sorry MAKH.BT.mass_energy_of_lin
#print axioms MAKH.BT.mass_energy_of_lin
assert_no_sorry MAKH.BT.mass_energy
#print axioms MAKH.BT.mass_energy
assert_no_sorry MAKH.BT.smooth_comparison
#print axioms MAKH.BT.smooth_comparison
assert_no_sorry MAKH.BT.mass_mono
#print axioms MAKH.BT.mass_mono
