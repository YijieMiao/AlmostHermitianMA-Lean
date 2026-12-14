module

public import MAKH.RawGauge
public import MAKH.Modulus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.MellinGauge
variable {f ζ : ℝ → ℝ} {r R : ℝ}
set_option maxHeartbeats 550000

/-- The multiplicative smoothing used immediately after Lemma 2.2. -/
def smooth (f ζ : ℝ → ℝ) (r : ℝ) := ∫ s in Ioc (1:ℝ) 2, f (s*r) * ζ s

/-- The differential operator on the kernel, with the sign removed. -/
def delta (ζ : ℝ → ℝ) (s : ℝ) := ζ s + s * deriv ζ s

private theorem delta_smooth (hζ : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (delta ζ) :=
  hζ.add (contDiff_id.mul (contDiff_infty_iff_deriv.mp hζ).2)

private theorem delta_support (h : tsupport ζ ⊆ Ioo 1 2) :
    tsupport (delta ζ) ⊆ Ioo 1 2 := by
  apply Set.Subset.trans _ h
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hne
  apply hx
  simp [delta,image_eq_zero_of_notMem_tsupport hne,deriv_of_notMem_tsupport hne]

private theorem bound (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) :
    ∃ C, ∀ s, ‖ζ s‖ ≤ C :=
  (HasCompactSupport.intro (isCompact_Icc (a:=1) (b:=2)) (fun _ hs =>
    image_eq_zero_of_notMem_tsupport (fun ht => hs (Ioo_subset_Icc_self (h ht))))).exists_bound_of_continuous
      hζ.continuous

private def kernel (f ζ : ℝ → ℝ) (r t : ℝ) := f t * ζ (t/r) / r

private theorem kernel_integrable (hf : Integrable f) (hζ : ContDiff ℝ ∞ ζ)
    (h : tsupport ζ ⊆ Ioo 1 2) (x : ℝ) : Integrable (kernel f ζ x) := by
  obtain ⟨C,hC⟩ := bound hζ h
  have hc : Continuous (fun t => ζ (t/x)) := hζ.continuous.comp (continuous_id.div_const _)
  exact (hf.mul_bdd hc.aestronglyMeasurable (c:=C) (Eventually.of_forall fun t => hC _)).div_const x

private theorem kernel_diff (hζ : ContDiff ℝ ∞ ζ) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun x => kernel f ζ x t) (-(kernel f (delta ζ) r t) / r) r := by
  have hd := (contDiff_infty_iff_deriv.mp hζ).1 (t/r)
  have hy := (hasDerivAt_const r t).fun_div (hasDerivAt_id' r) hr.ne'
  convert (((hd.hasDerivAt.comp r hy).const_mul (f t)).fun_div (hasDerivAt_id' r) hr.ne') using 1
  · rfl
  unfold kernel delta
  dsimp
  field_simp
  ring

private theorem full_diff (hf : Integrable f) (hζ : ContDiff ℝ ∞ ζ)
    (h : tsupport ζ ⊆ Ioo 1 2) (hr : 0 < r) :
    HasDerivAt (fun x => ∫ t, kernel f ζ x t) (-(∫ t, kernel f (delta ζ) r t) / r) r := by
  obtain ⟨C,hC⟩ := bound (delta_smooth hζ) (delta_support h)
  let B := fun t => ‖f t‖ * C / (r/2) / (r/2)
  have hb : Integrable B := ((hf.norm.mul_const _).div_const _).div_const _
  have hlim := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=B) (F:=kernel f ζ) (F':=fun x t => -(kernel f (delta ζ) x t) / x)
    (Ioi_mem_nhds (half_lt_self hr)) (Eventually.of_forall fun x =>
      (kernel_integrable hf hζ h x).aestronglyMeasurable) (kernel_integrable hf hζ h r)
    (((kernel_integrable hf (delta_smooth hζ) (delta_support h) r).neg.div_const r).aestronglyMeasurable)
  have hmain : ∀ᵐ t : ℝ, ∀ x ∈ Ioi (r/2), ‖-(kernel f (delta ζ) x t) / x‖ ≤ B t := by
    apply Eventually.of_forall
    intro t x hx
    have hx' := (half_pos hr).trans hx
    unfold B kernel
    rw [norm_div,norm_neg,norm_div,norm_mul,Real.norm_of_nonneg hx'.le]
    have hn := (norm_nonneg _).trans (hC 0)
    gcongr <;> first | exact hC _ | exact hx.le
  have hh := (hlim hmain hb (Eventually.of_forall fun t x hx =>
    kernel_diff hζ ((half_pos hr).trans hx) t)).2
  simpa only [integral_div,integral_neg] using hh

private theorem smooth_eq (h : tsupport ζ ⊆ Ioo 1 2) (hr : 0 < r) :
    smooth f ζ r = ∫ t, kernel f ζ r t := by
  unfold smooth kernel
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_div]
  · let g := fun t => f t * ζ (t/r)
    have ha : (fun s => f (s*r)*ζ s) = fun s => g (s*r) := by
      funext s
      simp only [g,mul_div_cancel_right₀ _ hr.ne']
    rw [ha,Measure.integral_comp_mul_right,abs_of_pos (inv_pos.mpr hr),smul_eq_mul,div_eq_inv_mul]
  · intro s hs
    rw [image_eq_zero_of_notMem_tsupport (f:=ζ) (fun ht => hs (Ioo_subset_Ioc_self (h ht))),mul_zero]


private theorem smooth_trunc (hr : r ∈ Ioo 0 (R/2)) :
    smooth f ζ r = smooth ((Ioc 0 R).indicator f) ζ r := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have ht : s*r ∈ Ioc (0:ℝ) R :=
    ⟨mul_pos (zero_lt_one.trans hs.1) hr.1,
      (mul_le_mul_of_nonneg_right hs.2 hr.1.le).trans (by linarith [hr.2])⟩
  simp only [indicator_of_mem ht]

/-- Differentiation of the dilated kernel only. The input need not be
continuous at any positive radius. -/
theorem smooth_deriv (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hr : r ∈ Ioo 0 (R/2)) :
    HasDerivAt (smooth f ζ) (-(smooth f (delta ζ) r) / r) r := by
  have hf : IntegrableOn f (Ioc 0 R) := by
    have hb : ∀ᵐ t ∂volume.restrict (Ioc 0 R), ‖t‖ ≤ R := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg ht.1.le]
      exact ht.2
    refine IntegrableOn.congr_fun (Integrable.mul_bdd hi
      (continuous_id (X:=ℝ)).aestronglyMeasurable hb) ?_ measurableSet_Ioc
    exact fun _ ht => div_mul_cancel₀ _ ht.1.ne'
  let g := (Ioc 0 R).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr hf
  rw [smooth_trunc (ζ:=delta ζ) hr,smooth_eq (delta_support h) hr.1]
  apply (full_diff hg hζ h hr.1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  exact (smooth_trunc ht).trans (smooth_eq h ht.1)

/-- Smoothness follows by repeating the same calculation with δζ. -/
theorem smooth_regular (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) :
    ContDiffOn ℝ ∞ (smooth f ζ) (Ioo 0 (R/2)) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing ζ with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (smooth_deriv hi hζ h hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun _ hx => (smooth_deriv hi hζ h hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (((ih (delta_smooth hζ) (delta_support h)).neg.div contDiffOn_id
      (fun _ hx => hx.1.ne'))).congr (fun _ hx => (smooth_deriv hi hζ h hx).deriv)

/-- The signed derivative formula from §2.3. -/
theorem smooth_identity (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hr : r ∈ Ioo 0 (R/2)) :
    r * deriv (smooth f ζ) r =
      -(∫ s in Ioc (1:ℝ) 2, f (s*r) * (ζ s + s * deriv ζ s)) := by
  rw [(smooth_deriv hi hζ h hr).deriv,mul_div_cancel₀ _ hr.1.ne']
  rfl

end MAKH.MellinGauge
