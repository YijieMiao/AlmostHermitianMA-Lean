module
public import MAKH.PeriodicDini
public import MAKH.Ellipticity

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At the extrema of the periodic lift the Hermitian Hessian has a
sign, so no a priori bound for the integration constant is needed. -/
theorem periodic_balance (e : OrthonormalBasis d ℝ V) (W : Matrix d ι ℂ)
    {u F : V → ℝ} {b A : ℝ} (hu : ContDiff ℝ 2 u)
    (hm : ∃ x, IsLocalMin u x) (hM : ∃ x, IsLocalMax u x)
    (hf : ∀ x, |F x| ≤ A)
    (he : ∀ x, let N := 1+project W (hessian e u x)
      N.PosDef ∧ N.det.re = Real.exp (F x+b)) : |b| ≤ A := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hM
  have hp := (project_nonneg W (minimum_hessian e (hu.contDiffAt (x:=x)) hx)).nonneg
  have hn := (project_nonneg W (minimum_hessian e (hu.neg.contDiffAt (x:=y)) hy.neg)).nonneg
  change 0 ≤ project W (hessian e (-u) y) at hn
  rw [Perron.hessian_neg,map_neg,neg_nonneg] at hn
  have h₁ := det_mono_pos (Matrix.PosDef.one (n:=ι) (R:=ℂ))
    (show (1:Matrix ι ι ℂ) ≤ 1+project W (hessian e u x) from le_add_of_nonneg_right hp)
  have h₂ := det_mono_pos (he y).1
    (show 1+project W (hessian e u y) ≤ 1 from add_le_of_nonpos_right hn)
  rw [(he x).2,Matrix.det_one,Complex.one_re,← Real.exp_zero,Real.exp_le_exp] at h₁
  rw [(he y).2,Matrix.det_one,Complex.one_re,← Real.exp_zero,Real.exp_le_exp] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁,(abs_le.mp (hf x)).2],
    by linarith only [h₂,(abs_le.mp (hf y)).1]⟩

end MAKH.Frozen
