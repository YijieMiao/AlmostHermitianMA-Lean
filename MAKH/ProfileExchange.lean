module

public import MAKH.Variance
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Exchange variations for the constrained maximizing displacement, MA §3.1

A simultaneous partial exchange replaces the shrinking pair of intervals
in the manuscript. The exchange fraction is a continuous function of the
violation of the desired sign. Its symmetry preserves the mean and convexity
preserves the pointwise constraint. Fubini then forces the sign for almost
every pair. The result works also for measures with atoms.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace Real

namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h R : α → E} {ρ : ℝ}

/-- One-sided first variation in every direction whose unit step preserves
the mean and the radius constraint. -/
def Stationary (μ : Measure α) (ρ : ℝ) (h R : α → E) : Prop :=
  ∀ Z : α → E, Integrable Z μ → (∫ x, Z x ∂μ) = 0 →
    (∀ᵐ x ∂μ, ‖h x + Z x‖ ≤ ρ) → (∫ x, ⟪R x, Z x⟫_ℝ ∂μ) ≤ 0

private theorem antisym_test_le (hv : Stationary μ ρ h R)
    (hR : Integrable R μ) {d : α × α → E} (hi : Integrable d (μ.prod μ))
    (hs : ∀ p, d p.swap = -d p) (hbound : ∀ᵐ p ∂μ.prod μ, ‖h p.1 + d p‖ ≤ ρ)
    {D : ℝ} (hd : ∀ᵐ p ∂μ.prod μ, ‖d p‖ ≤ D) :
    Integrable (fun p => ⟪R p.1, d p⟫_ℝ) (μ.prod μ) ∧
      (∫ p, ⟪R p.1, d p⟫_ℝ ∂μ.prod μ) ≤ 0 := by
  let Z := fun x => ∫ y, d (x,y) ∂μ
  have hz : (∫ x, Z x ∂μ) = 0 := by
    have he : (∫ p, -d p ∂μ.prod μ) = ∫ p, d p ∂μ.prod μ := by
      simpa only [hs] using (integral_prod_swap (μ := μ) (ν := μ) d)
    rw [integral_neg] at he
    rw [show (∫ x, Z x ∂μ) = ∫ p, d p ∂μ.prod μ from (integral_prod d hi).symm]
    have htwo : (2 : ℝ) • (∫ p, d p ∂μ.prod μ) = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact he
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hb : ∀ᵐ x ∂μ, ‖h x + Z x‖ ≤ ρ := by
    filter_upwards [ae_ae_of_ae_prod hbound, hi.prod_right_ae] with x hx hi'
    have hu := norm_integral_le_of_norm_le_const hx
    rw [integral_add (integrable_const _) hi', integral_const, probReal_univ,
      one_smul, mul_one] at hu
    exact hu
  have hF : Integrable (fun p => ⟪R p.1, d p⟫_ℝ) (μ.prod μ) := by
    apply ((hR.comp_fst μ).norm.mul_const D).mono'
      ((hR.comp_fst μ).aestronglyMeasurable.inner (𝕜 := ℝ) hi.aestronglyMeasurable)
    filter_upwards [hd] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  refine ⟨hF, ?_⟩
  rw [integral_prod _ hF]
  refine le_trans (le_of_eq ?_) (hv Z hi.integral_prod_left hz hb)
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_inner hx (R x)

private def fraction (s : ℝ) : ℝ := min 1 (max 0 s)

private theorem fraction_mem (s : ℝ) : 0 ≤ fraction s ∧ fraction s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem fraction_nonneg (s : ℝ) : 0 ≤ fraction s * s := by
  rcases le_total 0 s with h | h
  · exact mul_nonneg (fraction_mem s).1 h
  · simp [fraction, max_eq_left h]

private theorem sign_of_zero {s : ℝ} (h : fraction s * s = 0) : s ≤ 0 := by
  by_contra! hs
  exact (mul_pos (lt_min one_pos (lt_max_of_lt_right hs)) hs).ne' h

/-- The exchange sign holds on the whole product measure up to a null set.
The argument does not require interiority of the maximizing field. -/
theorem exchange_sign (hh : Integrable h μ) (hR : Integrable R μ)
    (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ) (hv : Stationary μ ρ h R) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ ⟪R p.1 - R p.2, h p.1 - h p.2⟫_ℝ := by
  let s := fun p : α × α => ⟪R p.1 - R p.2, h p.2 - h p.1⟫_ℝ
  let d := fun p : α × α => fraction (s p) • (h p.2 - h p.1)
  have hs (p : α × α) : s p.swap = s p := by
    dsimp only [s, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub (R p.1), ← neg_sub (h p.2), inner_neg_left, inner_neg_right, neg_neg]
  have hswap (p : α × α) : d p.swap = -d p := by
    dsimp only [d]
    rw [hs, Prod.fst_swap, Prod.snd_swap, ← smul_neg, neg_sub]
  have hm : AEStronglyMeasurable d (μ.prod μ) := by
    have hh' := ((hh.comp_snd μ).sub (hh.comp_fst μ)).aestronglyMeasurable
    have hR' := ((hR.comp_fst μ).sub (hR.comp_snd μ)).aestronglyMeasurable
    have hfrac : Continuous fraction := by unfold fraction; fun_prop
    have hs' : AEStronglyMeasurable s (μ.prod μ) := hR'.inner (𝕜 := ℝ) hh'
    exact (hfrac.comp_aestronglyMeasurable hs').smul hh'
  have hpair : ∀ᵐ p ∂μ.prod μ, ‖h p.1‖ ≤ ρ ∧ ‖h p.2‖ ≤ ρ :=
    (quasiMeasurePreserving_fst.ae hb).and (quasiMeasurePreserving_snd.ae hb)
  have hd : ∀ᵐ p ∂μ.prod μ, ‖d p‖ ≤ ρ + ρ := by
    filter_upwards [hpair] with p hp
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fraction_mem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fraction_mem _).2).trans
      ((norm_sub_le _ _).trans (add_le_add hp.2 hp.1))
  have hi : Integrable d (μ.prod μ) := (integrable_const _).mono' hm hd
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖h p.1 + d p‖ ≤ ρ := by
    filter_upwards [hpair] with p hp
    let t := fraction (s p)
    have ht : 0 ≤ t := (fraction_mem _).1
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (fraction_mem _).2
    have he : h p.1 + d p = (1 - t) • h p.1 + t • h p.2 := by
      change h p.1 + t • (h p.2 - h p.1) = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg ht']
    exact (add_le_add (mul_le_mul_of_nonneg_left hp.1 ht')
      (mul_le_mul_of_nonneg_left hp.2 ht)).trans_eq (by ring)
  let F := fun p : α × α => ⟪R p.1, d p⟫_ℝ
  obtain ⟨hF, hle⟩ := antisym_test_le hv hR hi hswap hbound hd
  have hsum (p : α × α) : F p + F p.swap = fraction (s p) * s p := by
    dsimp only [F]
    rw [hswap, inner_neg_right, Prod.fst_swap, ← sub_eq_add_neg, ← inner_sub_left]
    exact real_inner_smul_right _ _ _
  have hG : Integrable (fun p => F p + F p.swap) (μ.prod μ) := hF.add hF.swap
  have hg : 0 ≤ (fun p => F p + F p.swap) := fun p => by
    change (0 : ℝ) ≤ F p + F p.swap
    rw [hsum]
    exact fraction_nonneg _
  have hz : (∫ p, F p + F p.swap ∂μ.prod μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hg)
    have hFs : Integrable (fun p => F p.swap) (μ.prod μ) := hF.swap
    rw [integral_add hF hFs, integral_prod_swap]
    exact add_nonpos hle hle
  filter_upwards [(integral_eq_zero_iff_of_nonneg hg hG).mp hz] with p hp
  have hle' := sign_of_zero ((hsum p).symm.trans hp)
  dsimp only [s] at hle'
  rw [← neg_sub (h p.1), inner_neg_right, neg_nonpos] at hle'
  exact hle'

end MAKH.Profile
