module
public import DiniEndpoint.ABAUXParameters
/-!
# Comparison with preceding scores

We apply the tangent inequality to each preceding function before
taking the convex combination. The left side is affine in its Hessian.
-/
@[expose] public section
noncomputable section
open Set
namespace MAKH.AB.Auxiliary
set_option maxHeartbeats 1700000
variable {p : ℕ} {l K z q q' M H W Q β Y x y X Z : ℝ}

theorem tangent_weight (p : ℕ) (hl : 0 < l) (hK : 0 < K) (z q : ℝ) :
    weight p (l/K) q - weight p (z/K) q ≤ p*weight p (l/K) q*(1-z/l) := by
  have hn := le_max_right (z/l) 0
  have h : 1+(p:ℝ)*(z/l-1) ≤ max (z/l) 0 ^ p :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (le_max_left _ _) le_rfl) (Nat.cast_nonneg p))).trans
      (one_add_mul_sub_le_pow (by linarith only [hn]) p)
  have he : weight p (l/K) q*max (z/l) 0 ^ p = weight p (z/K) q := by
    unfold weight
    rw [max_eq_left (div_pos hl hK).le,mul_assoc,← mul_pow,
      mul_max_of_nonneg _ _ (div_pos hl hK).le,mul_zero,
      show l/K*(z/l) = z/K by field_simp]
  have h1 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ weight p (l/K) q by unfold weight; positivity)
  rw [he] at h1
  linarith only [h1]

theorem previous_weight (hl : 0 < l) (hK : 0 < K) (hH : 0 ≤ H) (hz : z/K ≤ H)
    (hq : q ≤ W) (hgap : |q-q'| ≤ Q*β) (hm : weight p (z/K) q' ≤ M)
    (hY : Y = weight p (l/K) q) :
    Y-M-drift p H W*Q*β ≤ p*Y*(1-z/l) := by
  have h := weight_sub_le (r:=q') p hH hz hz hq
  rw [sub_self,max_self,mul_zero,zero_add] at h
  have hd : 0 ≤ drift p H W := by unfold drift; positivity
  rw [hY]
  linarith only [tangent_weight p hl hK z q,hm,
    h.trans (mul_le_mul_of_nonneg_left hgap hd)]

theorem previous_mix (s : UnitSeg) {d : ℝ}
    (hx : Y-X-d ≤ p*Y*(1-x/l)) (hy : Y-Z-d ≤ p*Y*(1-y/l)) :
    Y-mix X Z s-d ≤ p*Y*(1-mix x y s/l) := by
  have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr s.property.2)
  have hy' := mul_le_mul_of_nonneg_left hy s.property.1
  unfold mix
  simp only [div_eq_mul_inv] at hx' hy' ⊢
  linarith only [hx',hy']

theorem upper_weight (p : ℕ) (hx : x ≤ H) (hH : 0 ≤ H) (hq : q ≤ W) :
    weight p x q ≤ Real.exp (p*W)*H^p :=
  mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)))
    (pow_le_pow_left₀ (le_max_right _ _) (max_le hx hH) _) (by positivity) (Real.exp_pos _).le

end MAKH.AB.Auxiliary
