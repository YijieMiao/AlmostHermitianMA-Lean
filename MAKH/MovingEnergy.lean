module

public import MAKH.MovingIndex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Variations of the energy and moving endpoint comparison

An equivalent proof of MA lines 575–625 uses the energy on a *fixed*
interval. The second derivative of the squared distance automatically
produces the negative radial correction. In the parallel trivialization
along each transverse geodesic, the longitudinal velocity is a Jacobi
field. Its initial velocity is the derivative of the full linear test
field. No second derivative bound for the distance is assumed.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace MAKH.Moving

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a r : ℝ} {T V W : ℝ × ℝ → E} {d : ℝ → ℝ}

private theorem slice_cont {F : Type*} [TopologicalSpace F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f (Icc (-a) a ×ˢ Icc 0 r)) {t : ℝ} (ht : t ∈ Icc (-a) a) :
    ContinuousOn (fun s => f (t,s)) (Icc 0 r) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨ht,hs⟩)

/-- Differentiation with respect to a parameter on a compact rectangle.
The integrable majorant follows from continuity of the partial derivative. -/
theorem rectangle_deriv {f g : ℝ × ℝ → ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (Icc (-a) a ×ˢ Icc 0 r))
    (hg : ContinuousOn g (Icc (-a) a ×ˢ Icc 0 r))
    (hd : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => f (u,s)) (g (t,s)) t)
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..r, f (u,s)) (∫ s in (0 : ℝ)..r, g (t,s)) t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  let μ := volume.restrict (Ioc (0 : ℝ) r)
  have hi (u : ℝ) (hu : u ∈ Ioo (-a) a) : Integrable (fun s => f (u,s)) μ :=
    ((slice_cont hf (Ioo_subset_Icc_self hu)).integrableOn_Icc (μ := volume)).mono_set
      Ioc_subset_Icc_self
  have hj : Integrable (fun s => g (t,s)) μ :=
    ((slice_cont hg (Ioo_subset_Icc_self ht)).integrableOn_Icc (μ := volume)).mono_set
      Ioc_subset_Icc_self
  have hn := isOpen_Ioo.mem_nhds ht
  have hb : Integrable (fun _ : ℝ => B) μ :=
    (continuousOn_const.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  simp_rw [intervalIntegral.integral_of_le hr.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u s => f (u,s))
    (F' := fun u s => g (u,s)) hn ?_ (hi t ht) hj.aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards [hn] with u hu using (hi u hu).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs u hu =>
      hB (u,s) ⟨Ioo_subset_Icc_self hu,Ioc_subset_Icc_self hs⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs u hu =>
      hd u hu s (Ioc_subset_Icc_self hs)

/-- Energy of the varied path on the original parameter interval. -/
def energy (T : ℝ × ℝ → E) (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, ‖T (t,s)‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Cauchy–Schwarz for the length of a competing curve. -/
theorem energy_comparison (hr : 0 < r) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 r))
    {b : ℝ} (hb : 0 ≤ b) (h : b ≤ ∫ s in (0 : ℝ)..r, ‖f s‖) :
    b ^ 2 ≤ r * ∫ s in (0 : ℝ)..r, ‖f s‖ ^ 2 := by
  have hi : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 r :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hr.le
  have hj : IntervalIntegrable (fun _ : ℝ => b ^ 2) volume 0 r :=
    continuousOn_const.intervalIntegrable_of_Icc hr.le
  have h1 := intervalIntegral.integral_mono_on hr.le
    ((hf.norm.intervalIntegrable_of_Icc (μ := volume) hr.le).const_mul (2 * r * b))
    ((hi.const_mul (r ^ 2)).add hj)
    (fun s _ => by nlinarith [sq_nonneg (r * ‖f s‖ - b)])
  rw [intervalIntegral.integral_add (hi.const_mul (r ^ 2)) hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * r * b by positivity)]


/-- First energy derivative in the parallel frame. -/
theorem energy_deriv (hr : 0 < r)
    (hT : ContinuousOn T (Icc (-a) a ×ˢ Icc 0 r))
    (hV : ContinuousOn V (Icc (-a) a ×ˢ Icc 0 r))
    (hTV : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => T (u,s)) (V (t,s)) t)
    {t : ℝ} (ht : t ∈ Ioo (-a) a) :
    HasDerivAt (energy T r) (∫ s in (0 : ℝ)..r, 2 * ⟪T (t,s), V (t,s)⟫) t :=
  rectangle_deriv (f := fun p => ‖T p‖ ^ 2) (g := fun p => 2 * ⟪T p, V p⟫)
    hr (hT.norm.pow 2) (continuousOn_const.mul (hT.inner hV))
    (fun u hu s hs => (hTV u hu s hs).norm_sq) ht

/-- Differentiating the integral a second time yields the second variation.
The acceleration term is kept, with its sign determined later by Jacobi. -/
theorem energy_second (hr : 0 < r) (ha : 0 < a)
    (hT : ContinuousOn T (Icc (-a) a ×ˢ Icc 0 r))
    (hV : ContinuousOn V (Icc (-a) a ×ˢ Icc 0 r))
    (hW : ContinuousOn W (Icc (-a) a ×ˢ Icc 0 r))
    (hTV : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => T (u,s)) (V (t,s)) t)
    (hVW : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => V (u,s)) (W (t,s)) t) :
    HasDerivAt (deriv (energy T r))
      (∫ s in (0 : ℝ)..r, 2 * (⟪T (0,s), W (0,s)⟫ + ‖V (0,s)‖ ^ 2)) 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have he : deriv (energy T r) =ᶠ[𝓝 0]
      (fun t => ∫ s in (0 : ℝ)..r, 2 * ⟪T (t,s), V (t,s)⟫) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact (energy_deriv hr hT hV hTV ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine rectangle_deriv (f := fun p => 2 * ⟪T p, V p⟫)
    (g := fun p => 2 * (⟪T p, W p⟫ + ‖V p‖ ^ 2))
    hr (continuousOn_const.mul (hT.inner hV))
    (continuousOn_const.mul ((hT.inner hW).add (hV.norm.pow 2))) ?_ hz
  intro t ht s hs
  have h := (HasDerivAt.inner ℝ (hTV t ht s hs) (hVW t ht s hs)).const_mul 2
  rw [real_inner_self_eq_norm_sq] at h
  exact h

/-- For a scalar C² function, the derivative is differentiable at the point. -/
theorem derivative_differentiable {x : ℝ} (hd : ContDiffAt ℝ 2 d x) :
    DifferentiableAt ℝ (deriv d) x := by
  have h := (hd.fderiv_right (m := 1) le_rfl).differentiableAt_one
  exact h.clm_apply (differentiableAt_const (1 : ℝ))

/-- Second derivative test, also for non-strict maxima. -/
theorem second_nonpos {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hg.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 0] (fun _ => g 0) := by
    filter_upwards [hg, hmin] with t ht ht'
    exact le_antisymm ht ht'
  have hz := hconst.deriv.deriv_eq
  simp at hz
  exact (ne_of_gt hpos) hz


/-- The scalar comparison at a contact of squared distance and energy.
Only the values of the energy and its derivatives at zero enter the result. -/
theorem contact_energy {f : ℝ → ℝ} (hr : 0 < r)
    (hd : ContDiffAt ℝ 2 d 0) (hd0 : d 0 = r) (hf : f 0 = r)
    (hf1 : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t) (hf2 : DifferentiableAt ℝ (deriv f) 0)
    (hc : ∀ᶠ t in 𝓝 0, d t ^ 2 ≤ r * f t) :
    2 * deriv d 0 = deriv f 0 ∧
    2 * (r * deriv (deriv d) 0 + (deriv d 0) ^ 2) ≤ r * deriv (deriv f) 0 := by
  let g := fun t => d t * d t - r * f t
  have hmax : IsLocalMax g 0 := by
    filter_upwards [hc] with t ht
    change d t * d t - r * f t ≤ d 0 * d 0 - r * f 0
    rw [hd0, hf, sub_self, ← sq]
    exact sub_nonpos.mpr ht
  have h1 : deriv g =ᶠ[𝓝 0] (fun t =>
      deriv d t * d t + d t * deriv d t - r * deriv f t) := by
    filter_upwards [hd.eventually (by simp),hf1] with t ht ht'
    have h := (ht.differentiableAt (by decide)).hasDerivAt
    exact ((h.mul h).sub (ht'.hasDerivAt.const_mul r)).deriv
  have hz := h1.eq_of_nhds
  rw [hmax.deriv_eq_zero, hd0] at hz
  have h := (hd.differentiableAt (by decide)).hasDerivAt
  have h' := (derivative_differentiable hd).hasDerivAt
  have h2 := ((h'.mul h).add (h.mul h')).sub (hf2.hasDerivAt.const_mul r)
  have hs := second_nonpos hmax ((hd.continuousAt.mul hd.continuousAt).sub
    (continuousAt_const.mul hf1.self_of_nhds.continuousAt))
  rw [h1.deriv_eq] at hs
  change deriv (deriv d * d + d * deriv d - fun y => r * deriv f y) 0 ≤ 0 at hs
  rw [h2.deriv, hd0] at hs
  constructor
  · apply mul_left_cancel₀ hr.ne'
    linarith
  · linarith

theorem fullField_deriv (X Y : E) (r s : ℝ) :
    HasDerivAt (fullField X Y r) ((1 / r) • (Y - X)) s := by
  have hd := (hasDerivAt_id' s).div_const r
  have h := ((hd.const_sub 1).smul_const X).add (hd.smul_const Y)
  rw [smul_sub, sub_eq_add_neg, add_comm]
  rw [neg_smul] at h
  exact h

/-- Initial data for the transverse Jacobi field obtained by varying the
central geodesic with the full field. We compute the first variation exactly. -/
theorem energy_initial {e : E} (X Y : E) (he : ‖e‖ = 1) (hr : 0 < r) (ha : 0 < a)
    (hT : ContinuousOn T (Icc (-a) a ×ˢ Icc 0 r))
    (hV : ContinuousOn V (Icc (-a) a ×ˢ Icc 0 r))
    (hTV : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => T (u,s)) (V (t,s)) t)
    (h0 : ∀ s ∈ Icc (0 : ℝ) r, T (0,s) = e)
    (h1 : ∀ s ∈ Icc (0 : ℝ) r, V (0,s) = deriv (fullField X Y r) s) :
    energy T r 0 = r ∧ deriv (energy T r) 0 = 2 * (⟪e,Y⟫ - ⟪e,X⟫) := by
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  constructor
  · have eq : EqOn (fun s => ‖T (0,s)‖ ^ 2) (fun _ => (1 : ℝ)) (uIcc 0 r) := by
      rw [uIcc_of_le hr.le]
      intro s hs
      dsimp only
      rw [h0 s hs, he, one_pow]
    rw [energy, intervalIntegral.integral_congr eq, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  · have eq : EqOn (fun s => 2 * ⟪T (0,s), V (0,s)⟫)
        (fun _ => 2 * (1 / r * (⟪e,Y⟫ - ⟪e,X⟫))) (uIcc 0 r) := by
      rw [uIcc_of_le hr.le]
      intro s hs
      dsimp only
      rw [h0 s hs, h1 s hs, (fullField_deriv X Y r s).deriv, inner_smul_right, inner_sub_right]
    rw [(energy_deriv hr hT hV hTV hz).deriv, intervalIntegral.integral_congr eq,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp


theorem fullField_le (X Y : E) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc 0 r) :
    ‖fullField X Y r s‖ ≤ ‖X‖ + ‖Y‖ := by
  have ha := div_nonneg hs.1 hr.le
  have hb := (div_le_one hr).mpr hs.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.mpr hb)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha))
    (mul_le_of_le_one_left (norm_nonneg _) hb)

/-- The curvature operator here uses the transverse direction `fullField`,
not the unit tangent `e`. Its quadratic dependence on that direction is
the usual curvature tensor bound. -/
theorem energy_acceleration {e : E} {K : ℝ} {A : ℝ → E →L[ℝ] E}
    (X Y : E) (he : ‖e‖ = 1) (hr : 0 < r) (hK : 0 ≤ K)
    (hc : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K * ‖fullField X Y r s‖ ^ 2)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
    ⟪e, -(A s e)⟫ + ‖deriv (fullField X Y r) s‖ ^ 2 ≤
      2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) + ‖Y-X‖ ^ 2 / r ^ 2 := by
  apply add_le_add
  · refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [he, one_mul, norm_neg]
    have hh := (A s).le_opNorm e
    rw [he, mul_one] at hh
    refine hh.trans ((hc s hs).trans ?_)
    rw [mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    refine (pow_le_pow_left₀ (norm_nonneg _) (fullField_le X Y hr s hs) 2).trans ?_
    nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
  · rw [(fullField_deriv X Y r s).deriv, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, div_pow, one_pow, div_mul_eq_mul_div, one_mul]

/-- Moving endpoint comparison, MA lines 575–625. The assumptions are
a smooth longitudinal velocity field in a parallel frame, its actual
transverse derivatives and Jacobi data, a tensor bound and the defining
length comparison for the distance. The distance has no prescribed first
or second derivative. The terminal vector is parallel translated back. -/
theorem moving_distance {e : E} {K : ℝ} {A : ℝ → E →L[ℝ] E}
    (X Y : E) (he : ‖e‖ = 1) (hr : 0 < r) (ha : 0 < a)
    (hK : 0 ≤ K) (hc : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K * ‖fullField X Y r s‖ ^ 2)
    (hT : ContinuousOn T (Icc (-a) a ×ˢ Icc 0 r))
    (hV : ContinuousOn V (Icc (-a) a ×ˢ Icc 0 r))
    (hW : ContinuousOn W (Icc (-a) a ×ˢ Icc 0 r))
    (hTV : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => T (u,s)) (V (t,s)) t)
    (hVW : ∀ t ∈ Ioo (-a) a, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun u => V (u,s)) (W (t,s)) t)
    (h0 : ∀ s ∈ Icc (0 : ℝ) r, T (0,s) = e)
    (h1 : ∀ s ∈ Icc (0 : ℝ) r, V (0,s) = deriv (fullField X Y r) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) r, W (0,s) = -(A s e))
    (hd : ContDiffAt ℝ 2 d 0) (hd0 : d 0 = r)
    (hlen : ∀ᶠ t in 𝓝 0, d t ≤ ∫ s in (0 : ℝ)..r, ‖T (t,s)‖) :
    deriv d 0 = ⟪e,Y⟫ - ⟪e,X⟫ ∧
    deriv (deriv d) 0 ≤ (‖Y-X‖ ^ 2 - (⟪e,Y⟫ - ⟪e,X⟫) ^ 2) / r +
      2 * K * r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hz' := Ioo_subset_Icc_self hz
  have hn := isOpen_Ioo.mem_nhds hz
  obtain ⟨hval,hfirst⟩ := energy_initial X Y he hr ha hT hV hTV h0 h1
  have hsecond := energy_second hr ha hT hV hW hTV hVW
  have hdiff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (energy T r) t := by
    filter_upwards [hn] with t ht
    exact (energy_deriv hr hT hV hTV ht).differentiableAt
  have hcomp : ∀ᶠ t in 𝓝 0, d t ^ 2 ≤ r * energy T r t := by
    have hp := hd.continuousAt.eventually (lt_mem_nhds (show 0 < d 0 by rwa [hd0]))
    filter_upwards [hn, hp, hlen] with t ht ht' ht''
    exact energy_comparison hr (slice_cont hT (Ioo_subset_Icc_self ht)) (le_of_lt ht') ht''
  obtain ⟨hfirst',hsecond'⟩ :=
    contact_energy hr hd hd0 hval hdiff hsecond.differentiableAt hcomp
  rw [hfirst] at hfirst'
  have hδ : deriv d 0 = ⟪e,Y⟫ - ⟪e,X⟫ := by linarith
  refine ⟨hδ, ?_⟩
  let B := 2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) + ‖Y-X‖ ^ 2 / r ^ 2
  have hi : ContinuousOn (fun s => 2 * (⟪T (0,s), W (0,s)⟫ + ‖V (0,s)‖ ^ 2)) (Icc 0 r) :=
    continuousOn_const.mul (((slice_cont hT hz').inner (slice_cont hW hz')).add
      ((slice_cont hV hz').norm.pow 2))
  have hb : deriv (deriv (energy T r)) 0 ≤ r * (2 * B) := by
    rw [hsecond.deriv]
    have hconst : (∫ _s in (0 : ℝ)..r, 2 * B) = r * (2 * B) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hr.le (hi.intervalIntegrable_of_Icc hr.le)
      (continuousOn_const.intervalIntegrable_of_Icc hr.le)
    intro s hs
    rw [h0 s hs, h1 s hs, h2 s hs]
    exact mul_le_mul_of_nonneg_left (energy_acceleration X Y he hr hK hc s hs) zero_le_two
  have hut := hsecond'.trans (mul_le_mul_of_nonneg_left hb hr.le)
  rw [hδ] at hut
  have heq : r * (r * (2 * B)) =
      2 * (2 * K * r ^ 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) + ‖Y-X‖ ^ 2) := by
    unfold B
    field_simp
  rw [heq] at hut
  field_simp
  linarith

end MAKH.Moving
