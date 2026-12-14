module

public import MAKH.ProfileLp

@[expose] public section

/-!
# Concentration at zero scale and moving centers, MA §3.1

The tangent potential is centered by subtracting its value at zero.
Here K and C include the weight W at the current center. No pointwise
smallness of the nonlinear residual w is imposed.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real InnerProductSpace

namespace MAKH.Profile

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : E → E} {U : E → ℝ} {T : E →L[ℝ] E} {ℓ : E}
  {K C ε δ ρ B σ : ℝ}

private theorem small_vector_bound (he : 0 ≤ ε)
    (ht : ∀ v, ‖v‖ ≤ δ →
      U v ≤ ⟪ℓ, v⟫_ℝ + (K+ε) / 2 * ‖v‖ ^ 2 ∧ ‖G v - ℓ - T v‖ ≤ ε * ‖v‖)
    (hu : ∀ v w, ‖v‖ ≤ δ → ‖w‖ ≤ ρ →
      U w ≤ U v + ⟪G v, w-v⟫_ℝ + C / 2 * ‖w-v‖ ^ 2)
    {a u : E} {s : ℝ} (ha : ‖s • a‖ ≤ δ) (hx : ‖u‖ ≤ ρ) :
    U u ≤ ⟪ℓ, u⟫_ℝ + ⟪T a, s • (u - s • a)⟫_ℝ +
      ((K+2*ε) / 2 * ‖s • a‖ ^ 2 + (C+ε) / 2 * ‖u - s • a‖ ^ 2) := by
  let v := s • a
  have heq : ⟪G v - ℓ - T v, u-v⟫_ℝ =
      ⟪G v, u-v⟫_ℝ - (⟪ℓ, u⟫_ℝ - ⟪ℓ, v⟫_ℝ) - ⟪T a, s • (u-v)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right ℓ, real_inner_smul_right,
      show T v = s • T a from map_smul T _ _, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨ht₁, ht₂⟩ := ht v ha
  have hd := (le_abs_self _).trans ((abs_real_inner_le_norm (G v - ℓ - T v) (u-v)).trans
    (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _)))
  have hh := hu v u ha hx
  rw [heq] at hd
  have hsq := mul_nonneg he (sq_nonneg (‖v‖ - ‖u-v‖))
  dsimp only [v] at hd ht₁ hh hsq
  linarith only [ht₁, hh, hd, hsq]

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [CompleteSpace E] {h : α → E} {z : α → ℝ}

/-- Uniform Taylor bounds at the small linear component suffice, even if
the original profiles have nonvanishing essential supremum. -/
theorem small_scale_numerator (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1) (hm : (∫ x, h x ∂μ) = 0)
    (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hB : 0 ≤ B) (he : 0 ≤ ε) (hC : C ≤ (1+B) * K)
    (hsmall : √(cost μ z B h) ≤ σ * δ) (hi : Integrable (fun x => U (h x)) μ)
    (ht : ∀ v, ‖v‖ ≤ δ →
      U v ≤ ⟪ℓ, v⟫_ℝ + (K+ε) / 2 * ‖v‖ ^ 2 ∧ ‖G v - ℓ - T v‖ ≤ ε * ‖v‖)
    (hu : ∀ v w, ‖v‖ ≤ δ → ‖w‖ ≤ ρ →
      U w ≤ U v + ⟪G v, w-v⟫_ℝ + C / 2 * ‖w-v‖ ^ 2) :
    (∫ x, U (h x) ∂μ) ≤ (K+2*ε) / 2 * cost μ z B h := by
  let a := coeff μ z h
  let w := fun x => h x - z x • a
  have ha : ‖a‖ ≤ δ := le_of_mul_le_mul_left
    ((cost_bounds hz hh hσ hs hB).2.2.trans hsmall) hσ
  have hl : MemLp (fun x => z x • a) 2 μ :=
    hz.smul (memLp_const (p := ⊤) a)
  have hw : MemLp w 2 μ := hh.sub hl
  have hzw : Integrable (fun x => z x • w x) μ := by
    apply (hz.norm.integrable_mul hw.norm).mono'
      (hz.aestronglyMeasurable.smul hw.aestronglyMeasurable)
    exact Eventually.of_forall fun x => (norm_smul (z x) (w x)).le
  have hh' := hh.integrable (by norm_num)
  have h₁ := hh'.const_inner (𝕜 := ℝ) ℓ
  have h₂ := hzw.const_inner (𝕜 := ℝ) (T a)
  have h₃ := hl.norm.integrable_sq.const_mul ((K+2*ε) / 2)
  have h₄ := hw.norm.integrable_sq.const_mul ((C+ε) / 2)
  have hd : Integrable (fun x => ⟪ℓ,h x⟫_ℝ + ⟪T a, z x • w x⟫_ℝ) μ :=
    h₁.add h₂
  have hv : Integrable (fun x =>
      (K+2*ε) / 2 * ‖z x • a‖ ^ 2 + (C+ε) / 2 * ‖w x‖ ^ 2) μ := h₃.add h₄
  have hint : (∫ x, U (h x) ∂μ) ≤ ∫ x, ⟪ℓ,h x⟫_ℝ + ⟪T a, z x • w x⟫_ℝ +
      ((K+2*ε) / 2 * ‖z x • a‖ ^ 2 + (C+ε) / 2 * ‖w x‖ ^ 2) ∂μ := by
    apply integral_mono_ae hi (show Integrable (fun x => ⟪ℓ,h x⟫_ℝ + ⟪T a, z x • w x⟫_ℝ +
      ((K+2*ε) / 2 * ‖z x • a‖ ^ 2 + (C+ε) / 2 * ‖w x‖ ^ 2)) μ from hd.add hv)
    filter_upwards [hzb, hb] with x hx hx'
    have hxa : ‖z x • a‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ha
    exact small_vector_bound he ht hu hxa hx'
  have h0 : (∫ x, z x • w x ∂μ) = 0 := orthogonal_moment hz hh hσ hs
  have hsq : (∫ x, ‖z x • a‖ ^ 2 ∂μ) = σ ^ 2 * ‖a‖ ^ 2 := by
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, hs]
  rw [integral_add hd hv, integral_add h₁ h₂, integral_add h₃ h₄, integral_inner hh',
    integral_inner hzw, hm, h0, inner_zero_right, inner_zero_right, zero_add, zero_add,
    integral_const_mul, integral_const_mul, hsq] at hint
  have hv' : 0 ≤ ∫ x, ‖w x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hc : C + ε ≤ (K + 2*ε) * (1+B) := by
    linarith only [hC, he, mul_nonneg he hB]
  rw [(cost_identity hz hh hσ hs B).2, mul_add]
  exact hint.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc zero_le_two) hv').trans_eq
      (by dsimp only [w, a]; ring)))

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- A moving center may be frozen at its limit, uniformly in the profile. -/
theorem moving_center_limit {V : ℕ → E → ℝ} {r : ℝ} {x : ℕ → α → E} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hclose : ∀ n v, ‖v‖ ≤ ρ → ‖V n v - U v‖ ≤ e n)
    (hb : ∀ n, ∀ᵐ i ∂μ, ‖x n i‖ ≤ ρ)
    (hvi : ∀ n, Integrable (fun i => V n (x n i)) μ)
    (hui : ∀ n, Integrable (fun i => U (x n i)) μ)
    (hlim : Tendsto (fun n => ∫ i, V n (x n i) ∂μ) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ i, U (x n i) ∂μ) atTop (𝓝 r) := by
  have h : Tendsto (fun n => (∫ i, V n (x n i) ∂μ) - ∫ i, U (x n i) ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [← integral_sub (hvi n) (hui n)]
    have hed := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun i => V n (x n i) - U (x n i)) (C := e n)
      ((hb n).mono fun i hi => hclose n _ hi)
    simpa only [probReal_univ, mul_one] using hed
  simpa only [sub_sub_cancel, sub_zero] using hlim.sub h

/-- The strict gap precludes vanishing positive costs whenever the local
numerator bounds hold at all sufficiently small scales. -/
theorem exclude_zero_scale {F A P : ℕ → ℝ} {m : ℝ}
    (hp : ∀ n, 0 < P n) (ha : ∀ n, 0 < A n)
    (hs : Tendsto (fun n => A n / P n) atTop (𝓝 1))
    (hl : Tendsto (fun n => F n / A n) atTop (𝓝 m)) (hg : K / 2 < m)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ n, P n ≤ d →
      F n ≤ (K+2*ε) / 2 * P n) : ¬ Tendsto P atTop (𝓝 0) := by
  intro h
  let ε := (m-K/2)/2
  obtain ⟨d,hd,hb⟩ := hc ε (by dsimp only [ε]; linarith)
  have ht : Tendsto (fun n => F n / P n) atTop (𝓝 m) := by
    have ht := hl.mul hs
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards with n
    exact div_mul_div_cancel₀ (ha n).ne'
  have hm : m ≤ (K+2*ε)/2 := by
    apply le_of_tendsto ht
    filter_upwards [h.eventually (ge_mem_nhds hd)] with n hn
    exact (div_le_iff₀ (hp n)).mpr (hb n hn)
  dsimp only [ε] at hm
  linarith


omit [CompleteSpace E] in
/-- A cubic Taylor remainder along the test line already suffices.
In this normalization U has been divided by W and I(t) denotes I(σt). -/
theorem strict_linear_test {X : E} {I : ℝ → ℝ} {b M c : ℝ}
    (hz : MemLp z 2 μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hK : 0 < K) (hM : 0 ≤ M) (hc : 0 < c) (hd : 0 < δ)
    (ht : ∀ s : ℝ, |s| ≤ δ → b*s + (K/2 - M*|s|) * s^2 ≤ U (s • X))
    (hi : ∀ t : ℝ, 0 < t → t ≤ δ → Integrable (fun x => U ((t * z x) • X)) μ)
    (hI : ∀ t : ℝ, 0 < t → t ≤ δ → c * √t ≤ I t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), K/2 <
      (∫ x, U ((t * z x) • X) ∂μ) / (σ ^ 2 * t ^ 2 * Real.exp (-I t)) := by
  have h₁ : Tendsto (fun t : ℝ => M * √t) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => M * √t) 0 := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi (0 : ℝ))
  have h₂ : Tendsto (fun t : ℝ => c * √t) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => c * √t) 0 := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s := Ioi (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hd), h₁.eventually (gt_mem_nhds (show 0 < K*c/8 by positivity)),
    h₂.eventually (ge_mem_nhds zero_lt_one)] with t ht₀ htd h₁' h₂'
  have ht' : 0 < t := ht₀
  have hp : M*t < K/8 * (c * √t) := by
    have hx := mul_lt_mul_of_pos_right h₁' (Real.sqrt_pos.mpr ht')
    rw [mul_assoc, Real.mul_self_sqrt ht'.le] at hx
    linarith
  have ha : 0 ≤ K/2 - M*t := by linarith [mul_le_mul_of_nonneg_left h₂' hK.le]
  have hgap : K/2 < (K/2 - M*t) * Real.exp (I t) := by
    have hlow : c * √t + 1 ≤ Real.exp (I t) :=
      (add_le_add_left (hI t ht' htd) 1).trans (Real.add_one_le_exp _)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlow ha)
    linarith only [hp, mul_le_mul_of_nonneg_left h₂' (mul_nonneg hM ht'.le),
      show 0 < K * (c * √t) by positivity]
  have hlin := (hz.integrable (by norm_num)).const_mul (b*t)
  have hquad := hz.integrable_sq.const_mul ((K/2 - M*t) * t^2)
  have hlo : (∫ x, b*t*z x + (K/2 - M*t) * t^2 * z x ^ 2 ∂μ) ≤
      (∫ x, U ((t * z x) • X) ∂μ) := by
    apply integral_mono_ae (hlin.add hquad) (hi t ht' htd)
    filter_upwards [hzb] with x hx
    have hx' : |t*z x| ≤ t := by
      rw [abs_mul, abs_of_pos ht']
      exact mul_le_of_le_one_right ht'.le hx
    apply le_trans _ (ht _ (hx'.trans htd))
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx' hM) (sq_nonneg (t*z x))]
  rw [integral_add hlin hquad, integral_const_mul, integral_const_mul, hzm, hs,
    mul_zero, zero_add] at hlo
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div_eq_mul_div]
  apply (lt_div_iff₀ (by positivity : 0 < σ ^ 2 * t ^ 2)).mpr
  linarith only [mul_lt_mul_of_pos_right hgap
    (show 0 < σ ^ 2 * t ^ 2 by positivity), mul_le_mul_of_nonneg_right hlo (Real.exp_pos (I t)).le]

end MAKH.Profile
