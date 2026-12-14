module

public import MAKH.BTSmoothPSH
public import MAKH.BTMaxReal
public import MAKH.Projection
public import Mathlib.Analysis.InnerProductSpace.Calculus


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem softMax_deriv_deriv {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    (1-step (g x-f x)) * deriv (deriv f) x + step (g x-f x) * deriv (deriv g) x ≤
      deriv (deriv fun s => softMax (f s) (g s)) x := by
  have he : deriv (fun s => softMax (f s) (g s)) =ᶠ[𝓝 x]
      fun s => deriv f s + step (g s-f s) * (deriv g s - deriv f s) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with s h₁ h₂
    have h₃ := (h₁.differentiableAt (by simp)).hasDerivAt
    have h₄ := (h₂.differentiableAt (by simp)).hasDerivAt
    exact (h₃.add ((positivePart_deriv _).comp s (h₄.sub h₃))).deriv
  have hf' := ((hf.derivWithin (m:=1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have hg' := ((hg.derivWithin (m:=1) le_rfl).differentiableAt (by simp)).hasDerivAt
  have h₁ := (step_smooth.differentiable (by simp) (g x - f x)).hasDerivAt.comp x
    (((hg.differentiableAt (by simp)).hasDerivAt).sub (hf.differentiableAt (by simp)).hasDerivAt)
  have hd := (hf'.add (h₁.mul (hg'.sub hf'))).deriv
  rw [he.deriv_eq]
  erw [hd]
  simp only [Function.comp_apply,Pi.sub_apply]
  nlinarith [mul_nonneg (show 0 ≤ deriv step (g x-f x) from step_mono.deriv_nonneg) (sq_nonneg (deriv g x-deriv f x))]

variable {J : E →L[ℝ] E} {f g : E → ℝ} {K : Set E}

/-- The additional square in the Levi form of a regularized maximum has
nonnegative coefficient. -/
theorem SmoothPSH.softMax (hf : SmoothPSH J f K) (hg : SmoothPSH J g K) :
    SmoothPSH J (fun y => BT.softMax (f y) (g y)) K := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := hf y hy
  obtain ⟨h₃,h₄⟩ := hg y hy
  have h₅ : ContDiffAt ℝ ∞ (fun t => BT.softMax (f t) (g t)) y :=
    h₁.add (positivePart_smooth.contDiffAt.comp y (h₃.sub h₁))
  refine ⟨h₅,fun X => ?_⟩
  have aux (V : E) :
      (1-step (g y-f y)) * Jet.d2 f y V V + step (g y-f y) * Jet.d2 g y V V ≤
        Jet.d2 (fun t => BT.softMax (f t) (g t)) y V V := by
    have hl : ContDiffAt ℝ 2 (fun t : ℝ => y+t • V) 0 := by fun_prop
    have hl' : y + (0:ℝ) • V = y := by simp
    have ha : ContDiffAt ℝ 2 (fun t : ℝ => f (y+t • V)) 0 :=
      (h₁.of_le (by simp)).comp_contDiffWithinAt_of_eq 0 hl hl'
    have hb : ContDiffAt ℝ 2 (fun t : ℝ => g (y+t • V)) 0 :=
      (h₃.of_le (by simp)).comp_contDiffWithinAt_of_eq 0 hl hl'
    unfold Jet.d2
    rw [← Chart.deriv_deriv_line (h₁.of_le (by simp)) V,
      ← Chart.deriv_deriv_line (h₃.of_le (by simp)) V,
      ← Chart.deriv_deriv_line (h₅.of_le (by simp)) V]
    simpa only [hl'] using softMax_deriv_deriv ha hb
  have hlo : 0 ≤ step (g y - f y) := Real.smoothTransition.nonneg _
  have hup : step (g y - f y) ≤ 1 := Real.smoothTransition.le_one _
  linarith only [aux X,aux (J X),mul_nonneg (sub_nonneg.mpr hup) (h₂ X),mul_nonneg hlo (h₄ X)]

theorem SmoothPSH.barrier (J : E →L[ℝ] E) (K : Set E) (z : E) (a b : ℝ)
    (ha : 0 ≤ a) : SmoothPSH J (fun y => a * ‖y-z‖^2 - b) K := by
  let v := fun y => a * ‖y-z‖^2 - b
  have hd : fderiv ℝ v = fun x => (2*a) • innerSL ℝ (x-z) := by
    funext x
    apply HasFDerivAt.fderiv
    have h := ((((hasFDerivAt_id (𝕜:=ℝ) x).sub_const z).norm_sq).const_mul a).sub_const b
    convert! h using 1
    ext X
    simp
    ring
  intro y _
  refine ⟨(contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)).sub contDiffAt_const,fun X => ?_⟩
  have hh : HasFDerivAt (fderiv ℝ v) ((2*a) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
    rw [hd]
    have h := (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const z)).const_smul (2*a)
    simpa [Function.comp_def] using! h
  change 0 ≤ Jet.d2 v y X X + Jet.d2 v y (J X) (J X)
  unfold Jet.d2
  rw [hh.fderiv]
  change 0 ≤ (2*a) * inner ℝ X X + (2*a) * inner ℝ (J X) (J X)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  positivity

end MAKH.BT
