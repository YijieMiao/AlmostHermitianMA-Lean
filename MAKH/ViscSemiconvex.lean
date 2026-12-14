module
public import MAKH.ViscAlex

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix
open scoped RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {x : E} {k : ℝ}

theorem central_lower (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2)) (x v : E) :
    2*f x ≤ f (x+v) + f (x-v) + 2*k*‖v‖^2 := by
  have H := h.2 (mem_univ (x+v)) (mem_univ (x-v))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • (x+v) + (1/2:ℝ) • (x-v) = x by module] at H
  simp only [smul_eq_mul] at H
  rw [norm_add_sq_real,norm_sub_sq_real] at H
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ}

theorem avg_lower (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f)
    (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2)) (r : ℝ) (x v : E) :
    2*avg μ f r x ≤ avg μ f r (x+v) + avg μ f r (x-v) + 2*k*‖v‖^2 := by
  let b := 2*k*‖v‖^2
  have hc := avg_integrable (μ:=μ) (continuous_const (y:=b)) r x
  have H : 2*avg μ f r x ≤ avg μ f r (x+v) + avg μ f r (x-v) + avg μ (fun _ => b) r x := by
    unfold avg
    erw [← integral_const_mul, ← integral_add (avg_integrable hf _ _) (avg_integrable hf _ _),
      ← integral_add ((avg_integrable hf r (x+v)).add (avg_integrable hf r (x-v))) hc]
    refine integral_mono ((avg_integrable hf _ _).const_mul _) (((avg_integrable hf _ _).add
      (avg_integrable hf _ _)).add hc) ?_
    intro z
    have ht := mul_le_mul_of_nonneg_left (central_lower h (x-r • z) v)
      ((bump E).nonneg_normed (μ:=μ) z)
    rw [show x-r • z+v = x+v-r • z by abel,show x-r • z-v = x-v-r • z by abel] at ht
    simp only [b, Pi.add_apply]
    linarith
  rwa [avg_const] at H

theorem avg_trace [Fintype d] [DecidableEq d] (e : OrthonormalBasis d ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Continuous f)
    (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2)) (hr : 0 < r) (x : E) :
    -(2*k*Fintype.card d) ≤ (hessian e (avg μ f r) x).trace := by
  let g := avg μ f r
  let p := fun s : ℝ => fun z : E => g (x + s • z)
  have hg : ContDiff ℝ 2 g := (avg_smooth μ hf hr).of_le (by simp)
  have hp (s : ℝ) : ContDiffAt ℝ 2 (p s) 0 := by unfold p;fun_prop
  have hq := (quad_smooth (0:E) (2*k)).contDiffAt (x:=0)
  have hm : IsLocalMin (p 1+p (-1)+quad 0 (2*k)) 0 := by
    apply Eventually.of_forall
    intro v
    simpa [p,g,quad,sub_eq_add_neg,two_mul] using avg_lower μ hf h r x v
  have HH := minimum_hessian e ((hp 1).add (hp (-1)) |>.add hq) hm
  have H (s : ℝ) : hessian e (p s) 0 = s^2 • hessian e g x := by
    have hs := shifted_d2 g x s 0
    rw [smul_zero,add_zero] at hs
    ext i j
    exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (e i) (e j)) hs
  change (hessian e (p 1+p (-1)+quad 0 (2*k)) 0).PosSemidef at HH
  rw [hessian_add _ (u:=p 1+p (-1)) ((hp 1).add (hp (-1))) hq,
    hessian_add _ (hp 1) (hp (-1)),quad_hessian,H,H] at HH
  have ht := HH.trace_nonneg
  simp only [trace_add,trace_smul,smul_eq_mul,trace_one] at ht
  change _ ≤ (hessian e g x).trace
  linarith

end MAKH.Regularize
