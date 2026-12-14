module
public import MAKH.BTFlux
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
namespace MAKH.BT

def posSq (t : ℝ) : ℝ := (max t 0)^2

theorem posSq_deriv (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  let F := fun x : ℝ => 2*max x 0
  have hc : Continuous F := by unfold F; fun_prop
  have he : posSq = fun x => ∫ a in (0:ℝ)..x, F a := by
    funext x
    rcases le_total 0 x with h|h
    · have h' : EqOn F (fun y => 2*y) (uIcc 0 x) := by
        intro y hy
        rw [uIcc_of_le h] at hy
        simp [F,max_eq_left hy.1]
      rw [intervalIntegral.integral_congr h',intervalIntegral.integral_const_mul,integral_id,
        posSq,max_eq_left h]
      ring
    · have h' : EqOn F (fun _ => (0:ℝ)) (uIcc 0 x) := by
        intro y hy
        rw [uIcc_of_ge h] at hy
        simp [F,max_eq_right hy.2]
      rw [intervalIntegral.integral_congr h',posSq,max_eq_right h]
      simp
  rw [he]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem posSq_C1 : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (posSq_deriv x).differentiableAt,?_⟩
  rw [show deriv posSq = fun x => 2*max x 0 from funext fun x => (posSq_deriv x).deriv]
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {J : E →L[ℝ] E} {x : E} {u : E → ℝ}

theorem mixed_posSq (J : E →L[ℝ] E) (v : Fin n → E) (h : DifferentiableAt ℝ u x) :
    mixed J v (posSq ∘ u) u x = (2*max (u x) 0) • mixed J v u u x := by
  have hd := ((posSq_deriv (u x)).comp_hasFDerivAt x h.hasFDerivAt).fderiv
  ext i k
  simp only [mixed,Matrix.of_apply,Matrix.smul_apply,dg,hd,smul_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul]
  ring

end MAKH.BT
