module

public import MAKH.BTLineKernel
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : E → ℝ} {B : ℝ}

set_option maxHeartbeats 600000

private theorem mean_transfer (hk : Integrable k volume) (hp : ∀ y, 0 ≤ k y)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B)
    {H : E × Circle → E} (hH : Continuous H)
    {f : E → ℝ} (hf : Integrable (fun y => k y * f y))
    (hs : ∀ y, k y ≠ 0 → f y ≤ ∫ a : Circle, u (H (y,a)) ∂angular) :
    (∫ y, k y * f y) ≤ ∫ a, ∫ y, k y * u (H (y,a)) ∂volume ∂angular := by
  have hk' : Integrable (fun y : E × Circle => k y.1) (volume.prod angular) :=
    (Integrable.comp_fst_iff (ν:=angular) (NeZero.ne angular)).mpr hk
  have hi : Integrable (fun y : E × Circle => k y.1 * u (H y)) (volume.prod angular) :=
    hk'.mul_bdd (hu.comp hH.measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb (H y)))
  rw [← integral_integral_swap hi]
  apply integral_mono hf hi.integral_prod_left
  intro y
  change k y * f y ≤ ∫ a, k y * u (H (y,a)) ∂angular
  rw [integral_const_mul]
  by_cases hy : k y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hs y hy) (hp y)

/-- The average lies above u by rotating each kernel vector. No
continuity of u, isotropy of J or radial monotonicity is assumed. -/
theorem convolution_majorizes (hJ : ∀ X, J (J X) = -X) (hk : Integrable k volume)
    (hp : ∀ y, 0 ≤ k y) (h₁ : (∫ y, k y) = 1)
    (hi : ∀ (a : Circle) y, k (spin J a y) = k y)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B)
    (hs : ∀ y, k y ≠ 0 → u x ≤ ∫ a : Circle, u (x + spin J a (-y)) ∂angular) :
    u x ≤ ∫ y, k y * u (x-y) := by
  have ht := mean_transfer hk hp hu hb (H:=fun p => x + spin J p.2 (-p.1))
    (continuous_const.add ((spin_continuous J).comp
      (continuous_fst.neg.prodMk continuous_snd))) (f:=fun _ => u x)
    (hk.mul_const _) hs
  have he (a : Circle) :
      (∫ y, k y * u (x + spin J a (-y))) = ∫ y, k y * u (x-y) := by
    have h := spin_integral hJ a (fun y => k y * u (x-y))
    have hn (y : E) : x + spin J a (-y) = x - spin J a y := by
      simp [spin,sub_eq_add_neg,add_comm]
    simpa only [hi,hn] using h
  simp only [he,integral_mul_const,h₁,one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

/-- The shifted line disks remain admissible in the preconvolution
domain. Fubini yields the same line submean inequality after smoothing. -/
theorem convolution_submean (J : E →L[ℝ] E) (hk : Integrable k volume)
    (hp : ∀ y, 0 ≤ k y) (hu : Measurable u) (hb : ∀ y, |u y| ≤ B) (X : E)
    (hs : ∀ y, k y ≠ 0 →
      u (x-y) ≤ ∫ a : Circle, u (x-y + spin J a X) ∂angular) :
    (∫ y, k y * u (x-y)) ≤ ∫ a : Circle, ∫ y, k y * u (x + spin J a X - y) ∂volume ∂angular := by
  have hf : Integrable (fun y => k y * u (x-y)) volume :=
    hk.mul_bdd (hu.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb (x-y)))
  have ht := mean_transfer hk hp hu hb (H:=fun p => x - p.1 + spin J p.2 X)
    ((continuous_const.sub continuous_fst).add
      ((spin_continuous J).comp (continuous_const.prodMk continuous_snd))) hf hs
  simpa only [sub_add_eq_add_sub] using ht

end MAKH.BT
