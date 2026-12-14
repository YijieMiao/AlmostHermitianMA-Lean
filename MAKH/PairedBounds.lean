module

public import MAKH.PairedSlice

@[expose] public section

/-!
# Bounds for the polarization of the weighted displacement penalty

MA §3.3. The estimate is quantitative, with a factor r multiplying
the unweighted L² norm of the vertical test.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h H Z : ℝ → V} {B p q r L x a b c d : ℝ}

theorem cost_of_sup (hh : ContinuousOn h segment) (hB : 0 ≤ B)
    (hb : ∀ z ∈ segment, ‖h z‖ ≤ a) :
    cost intervalLaw id B h ≤ (√(1+B)*a)^2 := by
  refine (cost_upper hh hB).2.trans ?_
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+B)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi := integral_mono_ae (law_int (hh.norm.pow 2)) (integrable_const (a ^ 2))
    (ae_segment.mono fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2)
  simpa using hi

theorem pair_bound (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : cost intervalLaw id B h ≤ a^2) (hq : cost intervalLaw id B H ≤ b^2) :
    |pair B h H| ≤ a*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (pair_sq_le hh hH hB).trans (mul_le_mul hp hq (cost_upper hH hB).1 (sq_nonneg _))

theorem speed_bound (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hB : 0 ≤ B) (hr : 0 < r) (hs : cost intervalLaw id B h = r^2)
    (hb : 0 ≤ b) (hp : cost intervalLaw id B H ≤ (b*r)^2) :
    |speed B r h H| ≤ b := by
  rw [speed,abs_div,abs_of_pos (by positivity : 0 < r^2),div_le_iff₀ (by positivity)]
  exact (pair_bound hh hH hB hr.le (by positivity) hs.le hp).trans (le_of_eq (by ring))

theorem pair_rms (hh : ContinuousOn h segment) (hZ : ContinuousOn Z segment)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hp : cost intervalLaw id B h ≤ a^2) :
    |pair B h Z| ≤ a * √(1+B) * √(∫ z, ‖Z z‖^2 ∂intervalLaw) := by
  refine MAKH.mixed_variation_le (b := pair B h Z) ?_ hp (cost_upper hZ hB).2 (by positivity)
    (integral_nonneg fun _ => sq_nonneg _ ) |>.trans ?_
  · intro s
    rw [← cost_shift hh hZ]
    exact (cost_upper (cont_shift hh hZ s) hB).1
  · rw [Real.sqrt_sq ha]


/-- The contribution of the cost to the mixed variation. Parameter a
bounds |ξ(X)|, b bounds √P(H)/r, c bounds |rp'+p²-2p|. -/
theorem mixed_cost_le (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hZ : ContinuousOn Z segment) (hB : 0 ≤ B) (hL : 0 ≤ L) (hr : 0 < r)
    (hs : cost intervalLaw id B h = r^2) (hb : 0 ≤ b)
    (hP : cost intervalLaw id B H ≤ (b*r)^2)
    (hp : |p| ≤ 2) (hx : |x| ≤ a) (hc : |q+p^2-2*p| ≤ c) :
    |L*r^2*mixedForm B r p q x h H Z| ≤
      ((2*a+2*b+c*b)*√(1+B))*L*r*√(∫ z, ‖Z z‖^2 ∂intervalLaw) := by
  have h1 := pair_rms hh hZ hB hr.le hs.le
  have h2 := pair_rms hH hZ hB (by positivity : 0 ≤ b*r) hP
  have h3 := speed_bound hh hH hB hr hs hb hP
  have he : L*r^2*mixedForm B r p q x h H Z =
      L*(p*x*pair B h Z + p*pair B H Z +
        (q+p^2-2*p)*speed B r h H*pair B h Z) := by
    unfold mixedForm speed
    field_simp
  rw [he,abs_mul,abs_of_nonneg hL]
  have ha := (abs_nonneg _).trans hx
  have hcn := (abs_nonneg _).trans hc
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) hL).trans ?_
  simp only [abs_mul]
  let t := √(∫ z, ‖Z z‖^2 ∂intervalLaw)
  calc
    _ ≤ L*(2*a*(r*√(1+B)*t) + 2*(b*r*√(1+B)*t) + c*b*(r*√(1+B)*t)) := by
      have ht : 0 ≤ t := Real.sqrt_nonneg _
      gcongr
    _ = _ := by unfold t; ring

end MAKH.Paired
