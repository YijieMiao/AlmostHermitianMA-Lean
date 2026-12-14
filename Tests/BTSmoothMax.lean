module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MAKH MAKH.BT Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example {J : E →L[ℝ] E} {K : Set E} {f g : E → ℝ}
    (hf : SmoothPSH J f K) (hg : SmoothPSH J g K) :
    SmoothPSH J (fun y => softMax (f y) (g y)) K :=
  hf.softMax hg

example {J : E →L[ℝ] E} {R B : ℝ} {z : E} {v : ℕ → E → ℝ}
    (hR : 0 < R) (hs : ∀ k, SmoothPSH J (v k) (closedBall z R))
    (ha : ∀ y ∈ closedBall z R, Antitone (fun j => v j y))
    (hb : ∀ k, ∀ y ∈ closedBall z R, |v k y| ≤ B) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ (w : ℕ → E → ℝ) (C : ℝ),
      (∀ k, SmoothPSH J (w k) (closedBall z R)) ∧
      (∀ y ∈ closedBall z R, Antitone (fun k => w k y)) ∧
      (∀ k, ∀ y ∈ closedBall z R, |w k y| ≤ C) ∧
      (∀ᶠ y in 𝓝ˢ (sphere z R), ∀ j k, w j y = w k y) ∧
      ∀ᶠ y in 𝓝ˢ (closedBall z r), ∀ k, w k y = v k y :=
  glue_sequence hR hs ha hb

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

example (J : E →L[ℝ] E) (v : Fin n → E) (z : E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {B : ℝ} (hB : 0 ≤ B) :
    ∃ β : E → ℝ, SmoothPSH J β (closedBall z R) ∧ ∀ f : E → ℝ,
      SmoothPSH J f (closedBall z R) → (∀ x ∈ closedBall z R, |f x| ≤ B) →
      (∀ ε ∈ Icc (0 : ℝ) 1,
        SmoothPSH J (fun x => softMax (f x+ε) (β x)) (closedBall z R) ∧
        (∀ᶠ x in 𝓝ˢ (sphere z R), softMax (f x+ε) (β x) = β x) ∧
        ∀ᶠ x in 𝓝ˢ (closedBall z r), softMax (f x+ε) (β x) = f x+ε) ∧
      ∀ φ : E → ℝ, ContinuousOn φ (closedBall z R) →
        Tendsto (fun ε => ∫ x in closedBall z R,
          φ x * density J v (fun y => softMax (f y+ε) (β y)) x) (𝓝 0)
          (𝓝 (∫ x in closedBall z R,
            φ x * density J v (fun y => softMax (f y+0) (β y)) x)) :=
  shared_barrier J v z hr hrR hB

assert_no_sorry MAKH.BT.SmoothPSH
#print axioms MAKH.BT.SmoothPSH
assert_no_sorry MAKH.BT.step
#print axioms MAKH.BT.step
assert_no_sorry MAKH.BT.step_smooth
#print axioms MAKH.BT.step_smooth
assert_no_sorry MAKH.BT.step_mono
#print axioms MAKH.BT.step_mono
assert_no_sorry MAKH.BT.step_reflect
#print axioms MAKH.BT.step_reflect
assert_no_sorry MAKH.BT.positivePart
#print axioms MAKH.BT.positivePart
assert_no_sorry MAKH.BT.positivePart_deriv
#print axioms MAKH.BT.positivePart_deriv
assert_no_sorry MAKH.BT.positivePart_smooth
#print axioms MAKH.BT.positivePart_smooth
assert_no_sorry MAKH.BT.positivePart_mono
#print axioms MAKH.BT.positivePart_mono
assert_no_sorry MAKH.BT.positivePart_reflect
#print axioms MAKH.BT.positivePart_reflect
assert_no_sorry MAKH.BT.positivePart_zero
#print axioms MAKH.BT.positivePart_zero
assert_no_sorry MAKH.BT.positivePart_eq
#print axioms MAKH.BT.positivePart_eq
assert_no_sorry MAKH.BT.positivePart_nonneg
#print axioms MAKH.BT.positivePart_nonneg
assert_no_sorry MAKH.BT.softMax
#print axioms MAKH.BT.softMax
assert_no_sorry MAKH.BT.softMax_comm
#print axioms MAKH.BT.softMax_comm
assert_no_sorry MAKH.BT.softMax_mono
#print axioms MAKH.BT.softMax_mono
assert_no_sorry MAKH.BT.softMax_left
#print axioms MAKH.BT.softMax_left
assert_no_sorry MAKH.BT.softMax_right
#print axioms MAKH.BT.softMax_right
assert_no_sorry MAKH.BT.softMax_bounds
#print axioms MAKH.BT.softMax_bounds
assert_no_sorry MAKH.BT.softMax_deriv_deriv
#print axioms MAKH.BT.softMax_deriv_deriv
assert_no_sorry MAKH.BT.SmoothPSH.softMax
#print axioms MAKH.BT.SmoothPSH.softMax
assert_no_sorry MAKH.BT.SmoothPSH.barrier
#print axioms MAKH.BT.SmoothPSH.barrier
assert_no_sorry MAKH.BT.SmoothPSH.congr
#print axioms MAKH.BT.SmoothPSH.congr
assert_no_sorry MAKH.BT.glue_sequence
#print axioms MAKH.BT.glue_sequence
assert_no_sorry MAKH.BT.partial_deriv
#print axioms MAKH.BT.partial_deriv
assert_no_sorry MAKH.BT.density_parametric
#print axioms MAKH.BT.density_parametric
assert_no_sorry MAKH.BT.integral_density_parametric
#print axioms MAKH.BT.integral_density_parametric
assert_no_sorry MAKH.BT.SmoothPSH.add_const
#print axioms MAKH.BT.SmoothPSH.add_const
assert_no_sorry MAKH.BT.shared_barrier
#print axioms MAKH.BT.shared_barrier
