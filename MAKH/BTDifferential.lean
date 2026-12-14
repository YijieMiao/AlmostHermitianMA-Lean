module
public import MAKH.BTDensity
public import MAKH.BTLinear
public import MAKH.BTSmoothPSH

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ContDiff ComplexConjugate
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : E →L[ℝ] E} {x : E} {n : ℕ} {u : E → ℝ}

def dir (J : E →L[ℝ] E) (X : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x X + Complex.I * fderiv ℝ f x (J X)

def dg (J : E →L[ℝ] E) (X : E) (f : E → ℝ) (x : E) : ℂ :=
  ↑(fderiv ℝ f x X) + Complex.I * ↑(fderiv ℝ f x (J X))

def bar (J : E →L[ℝ] E) (X : E) (f : E → ℝ) (x : E) : ℂ :=
  (↑(fderiv ℝ f x X) - Complex.I * ↑(fderiv ℝ f x (J X))) / 2

theorem bar_smooth (J : E →L[ℝ] E) (X : E) (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (bar J X u) x := by
  have hh (Y : E) : ContDiffAt ℝ ∞ (fun y => ((fderiv ℝ u y Y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)
  exact ((hh X).sub (contDiffAt_const.mul (hh (J X)))).div_const _

theorem dir_smooth (J : E →L[ℝ] E) (X : E) {f : E → ℂ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dir J X f) x := by
  have hh (Y : E) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y Y) x :=
    (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact (hh X).add (contDiffAt_const.mul (hh (J X)))

theorem dir_mul (J : E →L[ℝ] E) (X : E) {f g : E → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir J X (fun y => f y*g y) x = dir J X f x*g x + f x*dir J X g x := by
  unfold dir
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem dir_lift (J : E →L[ℝ] E) (X : E) (h : DifferentiableAt ℝ u x) :
    dir J X (fun y => ↑(u y)) x = dg J X u x := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  unfold dir dg
  change fderiv ℝ (Complex.ofRealCLM ∘ u) x X + Complex.I *
    fderiv ℝ (Complex.ofRealCLM ∘ u) x (J X) = _
  rw [hd]
  rfl

private theorem diff_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : ContDiffAt ℝ 2 f x) (Y X : E) :
    fderiv ℝ (fun y => fderiv ℝ f y Y) x X = fderiv ℝ (fderiv ℝ f) x X Y := by
  rw [fderiv_clm_apply (h.fderiv_right (m:=1) le_rfl).differentiableAt_one
    (differentiableAt_const Y)]
  simp

theorem dir_comm (J : E →L[ℝ] E) (X Y : E) {f : E → ℂ} (h : ContDiffAt ℝ 2 f x) :
    dir J X (dir J Y f) x = dir J Y (dir J X f) x := by
  have hd (v : E) : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    (h.fderiv_right (m:=1) le_rfl).differentiableAt_one.clm_apply (differentiableAt_const _)
  have he (v w : E) :
      fderiv ℝ (dir J v f) x w = fderiv ℝ (fderiv ℝ f) x w v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x w (J v) := by
    unfold dir
    rw [fderiv_fun_add (hd v) ((hd (J v)).const_mul _),fderiv_const_mul (hd (J v))]
    simp only [add_apply,smul_apply,smul_eq_mul,
      diff_apply h]
  unfold dir at *
  rw [he,he,he,he]
  have hs := h.isSymmSndFDerivAt (by simp)
  rw [hs X Y,hs X (J Y),hs (J X) Y,hs (J X) (J Y)]
  ring

theorem dir_bar (hJ : ∀ X, J (J X) = -X) (X Y : E) (h : ContDiffAt ℝ 2 u x) :
    dir J X (bar J Y u) x =
      (⟨Chart.complexHessian (fun _ => J) u x X (J Y),
        Chart.complexHessian (fun _ => J) u x X Y⟩ : ℂ) := by
  let P (Y : E) (y : E) : ℂ := fderiv ℝ u y Y
  have hd (Y : E) : DifferentiableAt ℝ (fun y => fderiv ℝ u y Y) x :=
    (h.fderiv_right (m:=1) le_rfl).differentiableAt_one.clm_apply (differentiableAt_const _)
  have hp (Y : E) : DifferentiableAt ℝ (P Y) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hd Y)
  have hp' (Y Z : E) : fderiv ℝ (P Y) x Z = ↑(fderiv ℝ (fderiv ℝ u) x Z Y) := by
    have hx := (Complex.ofRealCLM.hasFDerivAt.comp x (hd Y).hasFDerivAt).fderiv
    rw [← diff_apply h]
    exact DFunLike.congr_fun hx Z
  have hb (Z : E) :
      fderiv ℝ (bar J Y u) x Z =
      (↑(fderiv ℝ (fderiv ℝ u) x Z Y) -
        Complex.I * ↑(fderiv ℝ (fderiv ℝ u) x Z (J Y))) / 2 := by
    change fderiv ℝ (fun y => (P Y y - Complex.I * P (J Y) y) / 2) x Z = _
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const ((hp Y).fun_sub ((hp (J Y)).const_mul Complex.I)),
      fderiv_fun_sub (hp Y) ((hp (J Y)).const_mul _),fderiv_const_mul (hp (J Y))]
    simp [hp',mul_comm]
  have hc (Z W : E) :
      fderiv ℝ (Chart.dc (fun _ => J) u) x Z W = - fderiv ℝ (fderiv ℝ u) x Z (J W) := by
    simpa [Chart.realHessian,Chart.covJ] using
      Chart.covariant_dc 0 h (differentiableAt_const J) Z W
  have hc' (Z W : E) := h.isSymmSndFDerivAt (by simp) Z W
  rw [dir,hb,hb]
  simp only [Chart.complexHessian,Chart.type11,Chart.ddc,hc]
  simp only [hJ,map_neg,
    hc' Y (J X),hc' (J Y) X,hc' (J Y) (J X)]
  apply Complex.ext <;> simp <;> try rw [hc' Y X]
  all_goals ring

end MAKH.BT
