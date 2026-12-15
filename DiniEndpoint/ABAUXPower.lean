module
public import DiniEndpoint.ABComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Scalar estimates for the pth root of the weighted maximum. -/
@[expose] public section
noncomputable section
namespace MAKH.AB.Auxiliary
set_option maxHeartbeats 1000000

def cap (p : ℕ) (m q : ℝ) := m ^ (1/(p:ℝ)) * Real.exp (-q)

variable {p : ℕ} {m m' q q' x d b H : ℝ}

theorem exp_bound {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x-Real.exp y| ≤ Real.exp B*|x-y| := by
  have one (x y : ℝ) (hx : x ≤ B) : Real.exp x-Real.exp y ≤ Real.exp B*|x-y| := by
    have h := Real.add_one_le_exp (y-x)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
    exact (show Real.exp x - Real.exp y ≤ Real.exp x * (x-y) by linarith only [h]).trans
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg _)))
  have h := one _ x hy
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith only [h],one _ _ hx⟩

theorem cap_root (hp : 0 < p) :
    cap p (weight p x q) q = max x 0 := by
  have he : weight p x q = (Real.exp q * max x 0)^p := by
    rw [weight,mul_pow,Real.exp_nat_mul]
  rw [cap,he,one_div,Real.pow_rpow_inv_natCast (by positivity) hp.ne',
    mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem cap_majorant (hp : 0 < p) (h : weight p x q ≤ m) : x ≤ cap p m q := by
  refine (le_max_left x 0).trans ?_
  rw [← cap_root (q:=q) hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (by unfold weight; positivity) h (by positivity)) (Real.exp_pos _).le

private theorem root_le (hp : 0 < p) (hH : 1 ≤ H) (h₀ : 0 ≤ m) (hm : m ≤ H) :
    m ^ (1/(p:ℝ)) ≤ H := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  refine (Real.rpow_le_rpow h₀ hm (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le hH (one_div_le_one_div_of_le zero_lt_one hp')

private theorem root_gap (hp : 0 < p) (hH : 1 ≤ H) (hm' : 1/8 ≤ m') (hm : m ≤ H)
    (h₀ : 0 ≤ m) (hd : 0 ≤ d) (hle : m-m' ≤ d) :
    m ^ (1/(p:ℝ)) - m' ^ (1/(p:ℝ)) ≤ 8*H*d := by
  have hm₀ : 0 < m' := by linarith
  rcases le_or_gt m m' with h|h
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow h₀ h (by positivity))).trans (by positivity)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hq := Real.rpow_le_rpow_of_exponent_le (one_le_div hm₀ |>.mpr h.le)
    (one_div_le_one_div_of_le zero_lt_one hp')
  rw [div_one,Real.rpow_one,Real.div_rpow h₀ hm₀.le] at hq
  have hpos := Real.rpow_pos_of_pos hm₀ (1/(p:ℝ))
  have hdiv := (div_le_div_iff₀ hpos hm₀).mp hq
  have hupper := root_le hp hH hm₀.le (h.le.trans hm)
  have hmul := mul_le_mul hle hupper hpos.le hd
  have hsign := sub_nonneg.mpr (Real.rpow_le_rpow hm₀.le h.le
    (by positivity : 0 ≤ 1/(p:ℝ)))
  nlinarith only [hdiv,hmul,mul_nonneg (sub_nonneg.mpr hm') hsign]

theorem cap_gap (hp : 0 < p) (hH : 1 ≤ H)
    (hm' : 1/8 ≤ m') (hm : m ≤ H) (hmH : m' ≤ H) (h₀ : 0 ≤ m)
    (hd : 0 ≤ d) (hle : m-m' ≤ d)
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (hb : |q-q'| ≤ b) :
    cap p m q ≤ cap p m' q' + 8*H*d + H*b := by
  have h1 := root_gap hp hH hm' hm h₀ hd hle
  have h2 := root_le hp hH (by linarith : 0 ≤ m') hmH
  have h3 : Real.exp (-q) - Real.exp (-q') ≤ b := by
    have h := exp_bound (neg_nonpos.mpr hq) (neg_nonpos.mpr hq')
    rw [Real.exp_zero,one_mul,neg_sub_neg,abs_sub_comm q' q] at h
    exact (le_abs_self _).trans (h.trans hb)
  have h4 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-q)).le).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)))
  have h5 := (mul_le_mul_of_nonneg_left h3
    (Real.rpow_nonneg (by linarith : 0 ≤ m') (1/(p:ℝ)))).trans
      (mul_le_mul_of_nonneg_right h2 ((abs_nonneg _).trans hb))
  unfold cap
  linarith only [h4,h5]

theorem cap_touch (hp : 0 < p) (hH : 1 ≤ H)
    (hm : m ≤ H) (hq : 0 ≤ q) (hhi : 1/8 ≤ weight p x q)
    (hw : weight p x q ≤ m) (hd : 0 ≤ d) (ht : m-weight p x q ≤ d) :
    cap p m q - x ≤ 8*H*d := by
  have h := cap_gap hp hH hhi hm (hw.trans hm) (by linarith) hd ht hq hq
    (show |q-q| ≤ 0 by simp)
  have hx : 0 ≤ x := by
    by_contra! hn
    rw [weight,max_eq_right hn.le,zero_pow hp.ne',mul_zero] at hhi
    norm_num at hhi
  rw [cap_root hp,max_eq_left hx] at h
  linarith only [h]

end MAKH.AB.Auxiliary
