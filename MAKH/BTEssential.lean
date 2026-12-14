module

public import MAKH.BTLift

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Decreasing bounded limits of smooth local psh functions agree with
their essential upper representatives. The source of the mean-value
inequality is a higher dimensional Euclidean ball. -/
theorem Approx.essential (h : Approx J v z R u f) {a : ℝ} (ha : a < u z)
    (hr : 0 < r) (hr' : r < R) :
    0 < volume (ball z r ∩ {x | a < u x}) := by
  classical
  obtain ⟨T,hT,hl⟩ := exists_lift J
  obtain ⟨x,hx⟩ := hT z
  obtain ⟨δ,hδ,hmap⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (T.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [hx] using ball_mem_nhds z hr : ball z r ∈ 𝓝 (T x)))
  have hm : MapsTo T (closedBall x δ) (ball z r) := hmap
  let A := ball x δ
  have hb : MapsTo T A (ball z r) := hm.mono_left ball_subset_closedBall
  have hsub : ball z r ⊆ closedBall z R := (ball_subset_ball hr'.le).trans ball_subset_closedBall
  obtain ⟨w,B,hw,_,hwB,ht,_⟩ := h
  have hc (j : ℕ) : ContDiffOn ℝ 2 (w j ∘ T) (closedBall x δ) :=
    fun y hy => (((hw j _ (hsub (hm hy))).1.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp y
      T.contDiff.contDiffAt).contDiffWithinAt
  have hmean (j : ℕ) : volume.real A * w j z ≤ ∫ y in A, w j (T y) := by
    have hd : SmoothPSH J (w j) (ball z r) := fun y hy => hw j y (hsub hy)
    have hv := TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
      ((hc j).mono ball_subset_closedBall) (hc j).continuousOn
      (fun y hy => hl isOpen_ball hd y (hb hy))
    simpa only [Function.comp_apply,hx] using hv
  have hs : MeasurableSet A := measurableSet_ball
  have hf : volume A ≠ ⊤ := measure_ball_ne_top
  have hi : IntegrableOn (fun _ => B) A volume := integrableOn_const hf
  have hcw (j : ℕ) : AEStronglyMeasurable (fun y => w j (T y)) (volume.restrict A) :=
    ((hc j).continuousOn.mono ball_subset_closedBall).aestronglyMeasurable hs
  have ht' : ∀ᵐ y ∂volume.restrict A, Tendsto (fun j => w j (T y)) atTop (𝓝 (u (T y))) :=
    (ae_restrict_mem hs).mono fun y hy => ht _ (hsub (hb hy))
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => B) hcw hi
    (fun j => (ae_restrict_mem hs).mono fun y hy => hwB j _ (hsub (hb hy))) ht'
  have h0 : volume.real A * u z ≤ ∫ y in A, u (T y) :=
    le_of_tendsto_of_tendsto' ((ht z (mem_closedBall_self (hr.trans hr').le)).const_mul
      (volume.real A)) hlim hmean
  by_contra! hn
  let S := ball z r ∩ {y | a < u y}
  have hnull : volume S = 0 := le_zero_iff.mp hn
  have hS : ∀ᵐ y ∂volume, y ∈ (toMeasurable volume S)ᶜ := by
    rw [ae_iff]
    simpa [measure_toMeasurable] using hnull
  have htS := (ae_comp_linearMap_mem_iff T.toLinearMap volume volume hT
    (measurableSet_toMeasurable volume S).compl).mpr hS
  have hle : ∀ᵐ y ∂volume.restrict A, u (T y) ≤ a := by
    filter_upwards [ae_restrict_of_ae htS,ae_restrict_mem hs] with y hy hym
    exact not_lt.mp fun hlt => hy (subset_toMeasurable volume S ⟨hb hym,hlt⟩)
  have hI : IntegrableOn (fun y => u (T y)) A volume := hi.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hcw ht')
    ((ae_restrict_mem hs).mono fun y hy =>
      le_of_tendsto (ht _ (hsub (hb hy))).abs (Eventually.of_forall
        fun j => hwB j _ (hsub (hb hy))))
  have hu := h0.trans (integral_mono_ae hI (integrableOn_const hf) hle)
  rw [setIntegral_const,smul_eq_mul] at hu
  have hm0 : 0 < volume.real A := ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume ⟨x,mem_ball_self hδ⟩).ne') hf
  exact (mul_lt_mul_of_pos_left ha hm0).not_ge hu

end MAKH.BT
