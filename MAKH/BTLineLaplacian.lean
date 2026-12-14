module

public import MAKH.BTLineSubmean
public import MAKH.ViscInteriorRadial
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

open InnerProductSpace Laplacian
set_option maxHeartbeats 570000

/-- Restrict a smooth psh function to a genuine affine complex disk.
Both real coordinate derivatives are evaluated with the ambient
Fréchet Hessian, including the case where the disk is constant. -/
theorem laplacian_on_line {K : Set E} (hu : SmoothPSH J u K) (x X : E) {a : ℂ}
    (ha : x + spin J a X ∈ K) :
    ContDiffAt ℝ 2 (fun b : ℂ => u (x + spin J b X)) a ∧
    0 ≤ Δ (fun b : ℂ => u (x + spin J b X)) a := by
  let L := Complex.reCLM.smulRight X + Complex.imCLM.smulRight (J X)
  have hL (b : ℂ) : L b = spin J b X := rfl
  have h₀ : ContDiffAt ℝ 2 u (x + L a) := (hu _ ha).1.of_le (by simp)
  have hd (b : ℂ) : Jet.d2 (fun t => u (x + L t)) a b b =
      Jet.d2 u (x + L a) (L b) (L b) := by
    have he : (fun t => u (x + L a + L (t-a))) = (fun t => u (x + L t)) := by
      funext t
      rw [map_sub,add_assoc,add_sub_cancel]
    rw [← he,ViscInterior.d2_affine _ _ _ h₀]
  constructor
  · exact h₀.comp a (contDiffAt_const.add L.contDiff.contDiffAt)
  · rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    change 0 ≤ Jet.d2 (fun t => u (x + L t)) a 1 1 +
      Jet.d2 (fun t => u (x + L t)) a Complex.I Complex.I
    rw [hd,hd,show L 1 = X by simp [hL,spin],
      show L Complex.I = J X by simp [hL,spin]]
    exact (hu _ ha).2 X

/-- Surface-measure version of the circular submean inequality. -/
theorem smooth_psh_sphere {K : Set E} (hu : SmoothPSH J u K) (x X : E)
    (h : ∀ a : ℂ, ‖a‖ ≤ 1 → x + spin J a X ∈ K) :
    (volume : Measure ℂ).toSphere.real univ * u x ≤
      ∫ a : sphere (0 : ℂ) 1, u (x + spin J (a:ℂ) X) ∂(volume : Measure ℂ).toSphere := by
  have hd (a : ℂ) (ha : a ∈ closedBall (0:ℂ) 1) :=
    laplacian_on_line hu x X (h a (mem_closedBall_zero_iff.mp ha))
  have hh := TauCeti.mul_le_integral_toSphere_of_laplacian_nonneg
    (μ:=(volume:Measure ℂ)) (f:=fun a => u (x + spin J a X))
    (x₀:=0) (R:=1)
    (fun a ha => (hd a (ball_subset_closedBall ha)).1.contDiffWithinAt)
    (fun a ha => (hd a ha).1.continuousAt.continuousWithinAt)
    (fun a ha => (hd a (ball_subset_closedBall ha)).2) zero_le_one
  simpa only [show spin J 0 X = 0 by simp [spin],add_zero,one_smul,zero_add] using hh

end MAKH.BT
