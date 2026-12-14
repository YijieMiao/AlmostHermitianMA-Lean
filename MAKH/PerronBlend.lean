module

public import MAKH.PerronClassical
public import MAKH.FrozenChainSmooth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

open Real


/-- A one-sided smooth positive part. It vanishes exactly on the
nonpositive half-line, so subsequent local gluings are exact there. -/
def ramp (δ t : ℝ) := t * expNegInvGlue (t/δ)

theorem ramp_smooth (δ : ℝ) : ContDiff ℝ 2 (ramp δ) :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const δ))

variable {δ t : ℝ}

theorem ramp_zero (hδ : 0 < δ) (ht : t ≤ 0) : ramp δ t = 0 := by
  rw [ramp, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hδ.le),mul_zero]

theorem ramp_pos (hδ : 0 < δ) (ht : 0 < t) : ramp δ t = t * exp (-(δ/t)) := by
  rw [ramp,expNegInvGlue, ite_eq_right (by positivity : 0 < t/δ).not_ge,inv_div]

theorem ramp_bound (hδ : 0 < δ) (t : ℝ) :
    0 ≤ ramp δ t ∧ t-δ ≤ ramp δ t ∧ ramp δ t ≤ max 0 t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [ramp_zero hδ ht]
    exact ⟨le_rfl,by linarith,le_max_left _ _⟩
  rw [ramp_pos hδ ht,max_eq_right ht.le]
  refine ⟨by positivity,?_,mul_le_of_le_one_right ht.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))⟩
  calc
    _ = t * (-(δ/t) + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) ht.le

theorem ramp_support (hδ : 0 < δ) (t : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ s : ℝ, ramp δ t + a * (s-t) ≤ ramp δ s := by
  rcases le_or_gt t 0 with ht|ht
  · refine ⟨0,le_rfl,zero_le_one,fun s ↦ ?_⟩
    simpa [ramp_zero hδ ht] using (ramp_bound hδ s).1
  let a := exp (-(δ/t)) * (δ/t+1)
  have ha : a ≤ 1 := by
    calc
      _ ≤ exp (-(δ/t)) * exp (δ/t) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  refine ⟨a, by unfold a; positivity,ha,fun s ↦ ?_⟩
  rw [ramp_pos hδ ht]
  calc
    _ = exp (-(δ/t)) * ((δ/t+1)*s-δ) := by unfold a; field_simp; ring
    _ ≤ ramp δ s := by
      rcases le_or_gt s 0 with hs|hs
      · rw [ramp_zero hδ hs]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hs).trans hδ.le))
      rw [ramp_pos hδ hs]
      calc
        _ = s*exp (-(δ/t)) * (δ/t - δ/s + 1) := by field_simp; ring
        _ ≤ s*exp (-(δ/t)) * exp (δ/t - δ/s) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
        _ = _ := by rw [mul_assoc,← exp_add]; ring_nf

/-- A smooth minorant of max, equal to its first branch wherever that
branch dominates the second one. -/
def blend (δ : ℝ) (u v : V → ℝ) (x : V) := u x + ramp δ (v x - u x)

omit [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem blend_dom (hδ : 0 < δ) (hu : v x ≤ u x) : blend δ u v x = u x := by
  rw [blend, ramp_zero hδ (sub_nonpos.mpr hu), add_zero]

omit [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem blend_bounds (hδ : 0 < δ) (u v : V → ℝ) (x : V) :
    u x ≤ blend δ u v x ∧ v x - δ ≤ blend δ u v x ∧ blend δ u v x ≤ max (u x) (v x) := by
  obtain ⟨h1,h2,h3⟩ := ramp_bound hδ (v x - u x)
  unfold blend
  refine ⟨le_add_of_nonneg_right h1,by linarith,?_⟩
  simpa [add_max,add_sub_cancel] using add_le_add_right h3 (u x)

theorem blend_smooth (δ : ℝ) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (blend δ u v) x :=
  hu.add ((ramp_smooth δ).contDiffAt.comp x (hv.sub hu))

/-- Concavity preserves the differential inequality under the smooth
maximum. At x one supporting affine function to the ramp gives a
constant-weight combination with a lower Hessian in semidefinite order. -/
theorem blend_subsolution [Fintype d] (e : d → V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hconc : ConcaveOn ℝ univ G) (hδ : 0 < δ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hs : 0 ≤ G (hessian e u x)) (ht : 0 ≤ G (hessian e v x)) :
    0 ≤ G (hessian e (blend δ u v) x) := by
  obtain ⟨a,ha,ha',h⟩ := ramp_support hδ (v x - u x)
  let w := (1-a) • u + a • v
  have hb := sub_nonneg.mpr ha'
  have hw : ContDiffAt ℝ 2 w x := (hu.const_smul (1-a)).add (hv.const_smul a)
  have hi : 0 ≤ G (hessian e w x) := by
    unfold w
    rw [hessian_add (u := (1-a) • u) (v := a • v) e (hu.const_smul (1-a)) (hv.const_smul a), hessian_smul,hessian_smul]
    exact (add_nonneg (mul_nonneg hb hs) (mul_nonneg ha ht)).trans
      (hconc.2 (mem_univ _) (mem_univ _) hb ha (sub_add_cancel _ _))
  apply classical_upper e hl hell hw hi (blend_smooth δ hu hv)
  refine Eventually.of_forall fun z ↦ ?_
  change w z - blend δ u v z ≤ w x - blend δ u v x
  simp only [w,blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h (v z - u z)]

end MAKH.Perron
