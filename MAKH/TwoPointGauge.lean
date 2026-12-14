module

public import MAKH.TwoPointBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory Asymptotics
open scoped ContDiff
namespace MAKH.TwoPoint

def P (ψ : ℝ → ℝ) (r : ℝ) := r * deriv ψ r / ψ r

def Q (ψ : ℝ → ℝ) (r : ℝ) := r^2 * deriv (deriv ψ) r / ψ r

variable {S R : ℝ} {θ : ℝ → ℝ}

theorem sqrt_pq {r : ℝ} (h : 0 < r) :
    P Real.sqrt r = 1/2 ∧ Q Real.sqrt r = -1/4 := by
  have he (x : ℝ) (hx : 0 < x) : P Real.sqrt x = 1/2 := by
    unfold P
    rw [(Real.hasDerivAt_sqrt hx.ne').deriv]
    have hp := Real.sqrt_pos.mpr hx
    field_simp
    rw [Real.sq_sqrt hx.le]
  have hp : P Real.sqrt =ᶠ[𝓝 r] fun _ => 1/2 := by
    filter_upwards [Ioi_mem_nhds h] with x hx using he x hx
  have hd : DifferentiableAt ℝ (deriv Real.sqrt) r := by
    have h' := Real.hasDerivAt_sqrt h.ne'
    apply DifferentiableAt.congr_of_eventuallyEq
      (differentiableAt_const (c:= (1:ℝ)) |>.div
        (differentiableAt_const (c:= (2:ℝ)) |>.mul h'.differentiableAt)
          (show 2*√r ≠ 0 by positivity))
    filter_upwards [Ioi_mem_nhds h] with x hx using
      (Real.hasDerivAt_sqrt (show 0 < x from hx).ne').deriv
  have hn : Q Real.sqrt r = r * deriv (P Real.sqrt) r + P Real.sqrt r ^ 2 - P Real.sqrt r :=
    normalized_second_derivative (Real.hasDerivAt_sqrt h.ne').differentiableAt hd
      (Real.sqrt_pos.mpr h).ne'
  refine ⟨he r h,?_⟩
  rw [hn,hp.deriv_eq,he r h,deriv_const]
  norm_num

/-- Both the extension and the derivative calculations for the second
comparison are confined to the interval of Dini integrability. -/
theorem gauge_bounds (hs : 0 < S)
    (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 S)) :
    ContinuousOn (gaugePsi θ 1) (Icc 0 S) ∧ gaugePsi θ 1 0 = 0 ∧
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ r ∈ Icc 0 S,
      d*r ≤ gaugePsi θ 1 r ∧ gaugePsi θ 1 r ≤ D*r := by
  have hI : ContinuousOn (gaugeI θ) (Icc 0 S) := by
    rw [← uIcc_of_le hs.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr hi) left_mem_uIcc
  have hc := Real.continuous_exp.comp_continuousOn hI.neg
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.le) hc
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.le) hc
  refine ⟨(continuousOn_id.pow 1).mul hc,by simp [gaugePsi],
    _,_,Real.exp_pos (-gaugeI θ x),Real.exp_pos (-gaugeI θ y),?_⟩
  intro r hr
  rw [gaugePsi,pow_one,mul_comm r]
  exact ⟨mul_le_mul_of_nonneg_right (hx hr) hr.1,mul_le_mul_of_nonneg_right (hy hr) hr.1⟩

theorem gauge_smooth (hc : ContDiffOn ℝ ∞ θ (Ioi 0))
    (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 S)) :
    ContDiffOn ℝ ∞ (gaugePsi θ 1) (Ioo 0 S) := by
  have hI : ContDiffOn ℝ ∞ (gaugeI θ) (Ioo 0 S) := by
    have he (r : ℝ) (hr : r ∈ Ioo 0 S) := gaugeI_hasDerivAt hc.continuousOn hi hr
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun r hr => (he r hr).differentiableAt.differentiableWithinAt,?_⟩
    exact ((hc.mono Ioo_subset_Ioi_self).div contDiffOn_id
      (fun _ h => h.1.ne')).congr (fun r hr => (he r hr).deriv)
  exact (contDiffOn_id.pow 1).mul hI.neg.exp

end MAKH.TwoPoint

