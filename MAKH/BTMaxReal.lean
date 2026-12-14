module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT


open MeasureTheory

/-- Increasing smooth derivative of the regularized positive part. -/
def step (x : ℝ) : ℝ := Real.smoothTransition ((x+1)/2)

theorem step_smooth : ContDiff ℝ ∞ step := by
  unfold step
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

theorem step_mono : Monotone step :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem step_reflect (x : ℝ) : step (-x) + step x = 1 := by
  let u := (x+1)/2
  have h : (-x+1)/2 = 1-u := by unfold u; ring
  change Real.smoothTransition ((-x+1)/2) + Real.smoothTransition u = 1
  rw [h,Real.smoothTransition,Real.smoothTransition,sub_sub_cancel,
    add_comm (expNegInvGlue (1-u)),← add_div,add_comm,div_self]
  exact (Real.smoothTransition.pos_denom u).ne'

def positivePart (x : ℝ) : ℝ := ∫ t in (-1:ℝ)..x, step t

theorem positivePart_deriv (x : ℝ) : HasDerivAt positivePart (step x) x :=
  intervalIntegral.integral_hasDerivAt_right (step_smooth.continuous.intervalIntegrable _ _)
    step_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    step_smooth.continuous.continuousAt

theorem positivePart_smooth : ContDiff ℝ ∞ positivePart := by
  rw [contDiff_infty_iff_deriv,funext (fun x => (positivePart_deriv x).deriv)]
  exact ⟨fun x => (positivePart_deriv x).differentiableAt,step_smooth⟩

theorem positivePart_mono : Monotone positivePart := by
  apply monotone_of_deriv_nonneg (fun x => (positivePart_deriv x).differentiableAt)
  intro x
  rw [(positivePart_deriv x).deriv]
  exact Real.smoothTransition.nonneg _

theorem positivePart_reflect (x : ℝ) : positivePart x - positivePart (-x) = x := by
  let f := fun t => positivePart t - positivePart (-t) - t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h := ((positivePart_deriv t).sub
      ((positivePart_deriv (-t)).comp t (hasDerivAt_id' t).neg)).sub (hasDerivAt_id' t)
    simpa only [Function.comp_def,show step t - step (-t) * (-1) - 1 = 0 by
      linarith [step_reflect t]] using! h
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x 0
  exact sub_eq_zero.mp (he.trans (by simp [f]))

theorem positivePart_zero {x : ℝ} (hx : x ≤ -1) : positivePart x = 0 := by
  have he : EqOn step (fun _ => (0:ℝ)) (uIcc (-1) x) := by
    intro y hy
    rw [uIcc_of_ge hx] at hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hy.2])
  rw [positivePart,intervalIntegral.integral_congr he]
  simp

theorem positivePart_eq {x : ℝ} (hx : 1 ≤ x) : positivePart x = x := by
  simpa only [positivePart_zero (neg_le_neg hx),sub_zero] using positivePart_reflect x

theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x := by
  rcases le_total x (-1) with h|h
  · exact (positivePart_zero h).ge
  exact (positivePart_zero le_rfl).ge.trans (positivePart_mono h)

/-- A jointly smooth maximum, equal to the larger entry when separated
by one unit and always within one unit of the pointwise maximum. -/
def softMax (a b : ℝ) := a + positivePart (b-a)

theorem softMax_comm (a b : ℝ) : softMax a b = softMax b a := by
  have h := positivePart_reflect (a-b)
  rw [neg_sub] at h
  unfold softMax
  linarith

theorem softMax_mono {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) :
    softMax a c ≤ softMax b d := by
  refine le_trans (b:=softMax a d) (add_le_add le_rfl (positivePart_mono (by linarith))) ?_
  rw [softMax_comm,softMax_comm b]
  exact add_le_add le_rfl (positivePart_mono (by linarith))

theorem softMax_left {a b : ℝ} (h : b+1 ≤ a) : softMax a b = a := by
  rw [softMax,positivePart_zero (by linarith),add_zero]

theorem softMax_right {a b : ℝ} (h : a+1 ≤ b) : softMax a b = b := by
  rw [softMax_comm,softMax_left h]

theorem softMax_bounds (a b : ℝ) :
    max a b ≤ softMax a b ∧ softMax a b ≤ max a b + 1 := by
  constructor
  · apply max_le (le_add_of_nonneg_right (positivePart_nonneg _))
    change b ≤ softMax a b
    rw [softMax_comm]
    exact le_add_of_nonneg_right (positivePart_nonneg _)
  refine (softMax_mono (le_max_left a b) (le_max_right a b)).trans ?_
  rw [softMax,sub_self]
  exact add_le_add le_rfl ((positivePart_mono zero_le_one).trans_eq (positivePart_eq le_rfl))

end MAKH.BT
