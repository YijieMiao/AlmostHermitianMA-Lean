module

public import MAKH.CTWRealRegLift

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

/-- At order k+1 differentiate once, incorporating the old state and Dz·v into
the new coefficient data. The highest-order symbol is unchanged. The induction
hypothesis is polymorphic in the dimension of the coefficient data. -/
theorem gain (k : ℕ) (ha : α ≤ 1) (hfirst : FirstStep V α) (ho : IsOpen U)
    {z : V → Z} {u : V → ℝ} (F : Data V Z → ℝ) (hz : Reg α U (k+1) z)
    (hu : Reg α U 2 u) (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) :
    Reg α U (k+3) u := by
  induction k generalizing Z u with
  | zero => exact base_step ha hfirst ho F hz hu hzero hs he
  | succ k ih =>
    have hr := ih F (hz.lower ha ho) hu hzero hs he
    have hu3 : ContDiffOn ℝ 3 u U := by
      simpa using (hr.shrink ha ho (m := 3) (by omega)).cd ho
    refine reg_succ.mpr ⟨(reg_succ.mp hu).1, reg_assemble ha ho ?_⟩
    intro v
    have hv := ((reg_succ.mp hr).2.shrink ha ho (m := 2) (by omega)).clm ho
      (ContinuousLinearMap.apply ℝ ℝ v)
    exact ih (prolong F) (hz.params hr ha ho v) hv
      (fun x hx => prolong_eq ho (reg_succ.mp hz).1 hu3 hzero v x hx (hs x hx))
      (fun x hx => prolong_cd (hs x hx))
      (fun x hx => prolong_elliptic (hs x hx) (he x hx))

/-- A single local Schauder gain for all smooth equations at a given Hölder
exponent implies full interior smoothness in the presence of smooth data. -/
theorem smooth_of_first (_hα : 0 < α) (hα' : α < 1) (hfirst : FirstStep V α)
    (ho : IsOpen U) (z : V → Z) (u : V → ℝ) (F : Data V Z → ℝ)
    (hz : ContDiffOn ℝ ∞ z U) (hu : ContDiffOn ℝ 2 u U)
    (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) : ContDiffOn ℝ ∞ u U := by
  apply contDiffOn_infty.mpr
  intro k
  have hzk : Reg α U (k+1) z :=
    reg_of_cd hα'.le ho (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hz (k+2))
  exact ((gain k hα'.le hfirst ho F hzk (reg_two ho hu hH) hzero hs he).shrink
    hα'.le ho (m := k) (by omega)).cd ho

end MAKH.Boot
