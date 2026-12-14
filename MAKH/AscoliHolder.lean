module

public import MAKH.AscoliChart

@[expose] public section

/-!
# The fixed Hölder exponent in MA §4.3

The hypotheses here concern individual coordinate second derivatives.
First turn these into a common modulus for the bilinear Fréchet derivative.
For any smaller exponent, split close and distant pairs to obtain convergence
of the Hölder seminorm of the difference. The original exponent is retained
for the limiting function itself.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Real

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {τ : Type*} [Fintype τ] {α : ℝ}

private theorem linear_bound_basis {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OrthonormalBasis τ ℝ E) (L : E →L[ℝ] Y) (C : τ → ℝ)
    (h : ∀ j, ‖L (e j)‖ ≤ C j) : ‖L‖ ≤ ∑ j, C j := by
  have hC (j : τ) := (norm_nonneg _).trans (h j)
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ ↦ hC j) fun x ↦ ?_
  calc
    ‖L x‖ = ‖∑ j, e.repr x j • L (e j)‖ := by
      nth_rw 1 [← e.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ j, ‖e.repr x j • L (e j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, C j * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul,mul_comm,e.repr_apply_apply]
      have hn := norm_inner_le_norm (𝕜 := ℝ) (e j) x
      rw [e.norm_eq_one,one_mul] at hn
      exact mul_le_mul (h j) hn (norm_nonneg _) (hC j)
    _ = (∑ j, C j) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Convert bounds in an orthonormal coordinate basis to a bound in operator
norm. The factor is the sum of the original componentwise bounds. -/
theorem second_modulus_of_partials (e : OrthonormalBasis τ ℝ E) (u : E → ℝ)
    (C : τ → τ → ℝ) {x y : E} (hne : x ≠ y)
    (h : ∀ j k, partialHolderQuotient α u (e j) (e k) x y ≤ C j k) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      (∑ j, ∑ k, C j k) * ‖x - y‖ ^ α := by
  let L := fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y
  have hpos := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α
  have he (j k : τ) : ‖L (e j) (e k)‖ ≤ C j k * ‖x - y‖ ^ α := by
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀ hpos).mp (h j k)
  rw [Finset.sum_mul]
  apply linear_bound_basis e L
  intro j
  rw [Finset.sum_mul]
  exact linear_bound_basis e (L (e j)) _ (he j)

/-- The one-sided limit of the coordinate modulus used in the extraction. -/
theorem power_modulus (hα : 0 < α) (c : ℝ) :
    Tendsto (fun r : ℝ ↦ c * r ^ α) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_const.mul (Real.continuous_rpow_const hα.le) :
    Continuous (fun r : ℝ ↦ c * r ^ α)).continuousWithinAt (x := 0) (s := Ioi 0)
  have ht : Tendsto (fun r : ℝ ↦ c * r ^ α) (𝓝[>] 0) (𝓝 (c * (0 : ℝ) ^ α)) := h.tendsto
  rwa [Real.zero_rpow hα.ne',mul_zero] at ht


variable {U : Set E} {u : ℕ → E → ℝ} {v : E → ℝ} {C γ : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem smaller_exponent {f : ℕ → E → ℝ} {g : E → ℝ}
    (hγ : 0 < γ) (hγα : γ < α) (h : TendstoUniformlyOn f g atTop U)
    (hb : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → |f i x - f i y| ≤ C * ‖x-y‖ ^ α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      |(f i x - g x) - (f i y - g y)| / ‖x-y‖ ^ γ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (power_modulus (sub_pos.mpr hγα) (2*C)) ε hε
  have hδγ := Real.rpow_pos_of_pos hδ γ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2 * δ ^ γ)
    (mul_pos (half_pos hε) hδγ)] with i hi
  intro x hx y hy hne
  have hp := norm_sub_pos_iff.mpr hne
  have hpg := Real.rpow_pos_of_pos hp γ
  by_cases hxy : ‖x-y‖ < δ
  · have ht := hd (show ‖x-y‖ ∈ Ioi (0:ℝ) from hp)
      (by simpa [Real.dist_eq] using hxy)
    rw [Real.dist_eq, sub_zero,Real.rpow_sub hp,← mul_div_assoc] at ht
    have hg : |g x - g y| ≤ C * ‖x-y‖ ^ α :=
      le_of_tendsto ((h.tendsto_at hx).sub (h.tendsto_at hy)).abs
        (Eventually.of_forall fun j ↦ hb j x hx y hy hne)
    rw [sub_sub_sub_comm]
    refine (div_le_div_of_nonneg_right ?_ hpg.le).trans ((le_abs_self _).trans ht.le)
    refine (abs_sub _ _).trans ?_
    linarith only [hb i x hx y hy hne,hg]
  · have hz (z : E) (hz : z ∈ U) : |f i z - g z| ≤ ε/2 * δ ^ γ := by
      rw [← Real.dist_eq,dist_comm]
      exact (hi z hz).le
    refine (div_le_iff₀ hpg).mpr ((abs_sub _ _).trans ?_)
    have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) hγ.le) hε.le
    linarith only [hz x hx,hz y hy,hm]

private theorem partial_sub {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x)
    (hv : ContDiffAt ℝ 2 v x) (X Y : E) :
    secondPartial (w - v) X Y x = secondPartial w X Y x - secondPartial v X Y x := by
  have he : fderiv ℝ (w - v) =ᶠ[𝓝 x] fderiv ℝ w - fderiv ℝ v := by
    filter_upwards [hw.eventually (by simp),hv.eventually (by simp)] with t hwt hvt
    exact fderiv_sub (hwt.differentiableAt (by simp)) (hvt.differentiableAt (by simp))
  unfold secondPartial
  rw [he.fderiv_eq,fderiv_sub (hw.fderiv_right (m := 1) le_rfl).differentiableAt_one
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt_one]
  rfl

/-- The seminorm of the difference converges to zero for every strictly
smaller positive exponent. There is no dependence of the subsequence
on the exponent. -/
theorem smaller_partial_limit (hγ : 0 < γ) (hγα : γ < α)
    (hu : ∀ i, ∀ z ∈ U, ContDiffAt ℝ 2 (u i) z)
    (hv : ∀ z ∈ U, ContDiffAt ℝ 2 v z)
    (h₂ : TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u i)))
      (fderiv ℝ (fderiv ℝ v)) atTop U) (X Y : E)
    (hb : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → partialHolderQuotient α (u i) X Y x y ≤ C) :
    Tendsto (fun i ↦ partialHolderSeminorm γ (u i - v) X Y U) atTop (𝓝 0) := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ Y).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) X)
  have hL := ContinuousLinearMap.uniformContinuous (E₁ := E →L[ℝ] E →L[ℝ] ℝ) (E₂ := ℝ) L
  have h : TendstoUniformlyOn (fun i ↦ secondPartial (u i) X Y) (secondPartial v X Y) atTop U :=
    hL.comp_tendstoUniformlyOn h₂
  have hn (i : ℕ) : 0 ≤ partialHolderSeminorm γ (u i - v) X Y U := by
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,y,_,_,rfl⟩
    unfold partialHolderQuotient
    positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hm := smaller_exponent (C := C) hγ hγα h
    (fun i x hx y hy hne ↦ (div_le_iff₀
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α)).mp (hb i x hx y hy hne)) (half_pos hε)
  filter_upwards [hm] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn i)]
  refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
  rintro _ ⟨x,hx,y,hy,hne,rfl⟩
  unfold partialHolderQuotient
  rw [partial_sub (hu i x hx) (hv x hx),partial_sub (hu i y hy) (hv y hy)]
  exact hi x hx y hy hne

end MAKH.Chart
