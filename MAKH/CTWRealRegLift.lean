module

public import MAKH.CTWRealLinearize

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

theorem Reg.shrink {m : ℕ} (hf : Reg α U k f) (ha : α ≤ 1) (ho : IsOpen U)
    (hle : m ≤ k) : Reg α U m f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact ih (hf.lower ha ho)

theorem reg_two (ho : IsOpen U) (hu : ContDiffOn ℝ 2 f U)
    (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ f))) : Reg α U 2 f := by
  have hp := hu.fderiv_of_isOpen ho (m := 1) (by norm_num)
  exact reg_succ.mpr ⟨hu.differentiableOn (by norm_num), reg_succ.mpr
    ⟨hp.differentiableOn one_ne_zero, reg_zero.mpr
      ⟨hp.fderiv_of_isOpen ho (by norm_num), hH⟩⟩⟩

theorem Reg.params {z : V → Z} {u : V → ℝ} (hz : Reg α U (k+1) z)
    (hu : Reg α U (k+2) u) (ha : α ≤ 1) (ho : IsOpen U) (v : V) :
    Reg α U k (Boot.params z u v) := by
  have hp := (reg_succ.mp hu).2
  have hs : Reg α U k (state z u) :=
    (hz.lower ha ho).pair ((hp.lower ha ho).pair (reg_succ.mp hp).2 ho) ho
  exact hs.pair ((reg_succ.mp hz).2.clm ho (ContinuousLinearMap.apply ℝ Z v)) ho

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

theorem base_step (ha : α ≤ 1) (hfirst : FirstStep V α) (ho : IsOpen U)
    {z : V → Z} {u : V → ℝ} (F : Data V Z → ℝ) (hz : Reg α U 1 z) (hu : Reg α U 2 u)
    (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) :
    Reg α U 3 u := by
  have h := hfirst ho z u F (by simpa using hz.cd ho)
    (reg_zero.mp (reg_succ.mp hz).2).2 (by simpa using hu.cd ho)
    (reg_zero.mp (reg_succ.mp (reg_succ.mp hu).2).2).2 hzero hs he
  exact reg_succ.mpr ⟨(reg_succ.mp hu).1, reg_assemble ha ho
    (fun v => reg_two ho (h v).1 (h v).2)⟩

end MAKH.Boot
