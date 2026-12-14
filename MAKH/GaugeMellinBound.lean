module

public import MAKH.GaugeMellin
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.MellinGauge
variable {f ζ : ℝ → ℝ} {r R : ℝ}
set_option maxHeartbeats 550000

/-- A smooth probability kernel with topological support strictly inside
the interval, including the endpoints of the support. -/
theorem exists_kernel :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ Ioo 1 2 ∧
      (∀ x, 0 ≤ ζ x) ∧ (∫ x in Ioc (1:ℝ) 2, ζ x) = 1 := by
  let φ : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hs : tsupport (φ.normed volume) ⊆ Ioo 1 2 := by
    rw [φ.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -(1/4:ℝ) ≤ x-3/2 ∧ x-3/2 ≤ 1/4 at hx
    constructor <;> linarith
  refine ⟨φ.normed volume,φ.contDiff_normed,hs,φ.nonneg_normed,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,φ.integral_normed]
  exact fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Ioc_self (hs h)))

private theorem range_mem (hr : r ∈ Ioc 0 (R/2)) {s : ℝ} (hs : s ∈ Icc 1 2) :
    s*r ∈ Ioc (0:ℝ) R :=
  ⟨mul_pos (zero_lt_one.trans_le hs.1) hr.1,
   (mul_le_mul_of_nonneg_right hs.2 hr.1.le).trans (by linarith [hr.2])⟩

private theorem smooth_integrable (hm : MonotoneOn f (Ioc 0 R)) (hc : Continuous ζ)
    (hr : r ∈ Ioc 0 (R/2)) :
    IntegrableOn (fun s => f (s*r)*ζ s) (Ioc 1 2) := by
  have hg : MonotoneOn (fun s => f (s*r)) (Icc 1 2) := fun _ hx _ hy hxy =>
    hm (range_mem hr hx) (range_mem hr hy) (mul_le_mul_of_nonneg_right hxy hr.1.le)
  exact ((hg.integrableOn_isCompact isCompact_Icc).mul_continuousOn
    hc.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem smooth_mono (hm : MonotoneOn f (Ioc 0 R)) (hc : Continuous ζ)
    (hn : ∀ s, 0 ≤ ζ s) :
    MonotoneOn (smooth f ζ) (Ioc 0 (R/2)) := by
  intro x hx y hy hxy
  apply setIntegral_mono_on (smooth_integrable hm hc hx) (smooth_integrable hm hc hy)
    measurableSet_Ioc
  intro s hs
  exact mul_le_mul_of_nonneg_right (hm (range_mem hx (Ioc_subset_Icc_self hs))
    (range_mem hy (Ioc_subset_Icc_self hs)) (mul_le_mul_of_nonneg_left hxy
      (zero_lt_one.trans hs.1).le)) (hn s)

/-- Pointwise sandwich controlling both majorization and Dini
integrability. The original input may have jumps. -/
theorem smooth_bounds (hm : MonotoneOn f (Ioc 0 R)) (hc : Continuous ζ)
    (hn : ∀ s, 0 ≤ ζ s) (h1 : (∫ s in Ioc (1:ℝ) 2, ζ s) = 1)
    (hr : r ∈ Ioc 0 (R/2)) : f r ≤ smooth f ζ r ∧ smooth f ζ r ≤ f (2*r) := by
  have hi := smooth_integrable hm hc hr
  have hζ : IntegrableOn ζ (Ioc 1 2) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have eq (a : ℝ) : (∫ s in Ioc (1:ℝ) 2, a * ζ s) = a := by
    rw [integral_const_mul,h1,mul_one]
  constructor
  · refine (eq (f r)).symm.le.trans (setIntegral_mono_on (hζ.const_mul _) hi measurableSet_Ioc ?_)
    intro s hs
    exact mul_le_mul_of_nonneg_right
      (hm ⟨hr.1,by linarith [hr.1,hr.2]⟩ (range_mem hr (Ioc_subset_Icc_self hs))
        (le_mul_of_one_le_left hr.1.le hs.1.le)) (hn s)
  · refine le_trans (setIntegral_mono_on hi (hζ.const_mul _) measurableSet_Ioc ?_) (eq _).le
    intro s hs
    exact mul_le_mul_of_nonneg_right
      (hm (range_mem hr (Ioc_subset_Icc_self hs)) (range_mem hr ⟨by norm_num,le_rfl⟩)
        (mul_le_mul_of_nonneg_right hs.2 hr.1.le)) (hn s)

theorem smooth_dini (hR : 0 < R) (hm : MonotoneOn f (Ioc 0 R))
    (hp : ∀ t ∈ Ioc 0 R, 0 ≤ f t) (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hc : Continuous ζ) (hn : ∀ s, 0 ≤ ζ s) (h1 : (∫ s in Ioc (1:ℝ) 2, ζ s) = 1) :
    IntegrableOn (fun t => smooth f ζ t / t) (Ioc 0 (R/2)) := by
  have hs (t) (ht : t ∈ Ioc 0 (R/2)) :=
    (hp t ⟨ht.1,ht.2.trans (half_lt_self hR).le⟩).trans (smooth_bounds hm hc hn h1 ht).1
  have hsum := (dini_iff_summable_geometric hR (by norm_num : (0:ℝ)<1/2)
    (by norm_num) hm hp).mp hi
  apply (dini_iff_summable_geometric (half_pos hR) (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (smooth_mono hm hc hn) hs).mpr
  have hmem (i : ℕ) : R/2*(1/2:ℝ)^i ∈ Ioc 0 (R/2) :=
    ⟨by positivity,mul_le_of_le_one_right (half_pos hR).le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  refine hsum.of_nonneg_of_le (fun i => hs _ (hmem i)) ?_
  intro i
  apply (smooth_bounds hm hc hn h1 (hmem i)).2.trans_eq
  congr 1
  ring

/-- The lower bound in the final integral line of the proof. -/
theorem gauge_lower (hm : MonotoneOn f (Ioc 0 R)) (hp : ∀ t ∈ Ioc 0 R, 0 ≤ f t)
    (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R)) (hr : r ∈ Ioc 0 R) :
    Real.log 2 * f (r/2) ≤ gaugeI f r := by
  have ha := (dini_annulus (half_pos hr.1) (half_lt_self hr.1).le hr.2 hm).1
  rw [show r/(r/2) = 2 by have := hr.1.ne'; field_simp,mul_comm] at ha
  rw [gaugeI,intervalIntegral.integral_of_le hr.1.le]
  refine ha.trans (setIntegral_mono_set (hi.mono_set (Ioc_subset_Ioc le_rfl hr.2)) ?_
    (Eventually.of_forall (Ioc_subset_Ioc (half_pos hr.1).le le_rfl)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (hp t ⟨ht.1,ht.2.trans hr.2⟩) ht.1.le

end MAKH.MellinGauge
