module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Set Metric
open scoped InnerProductSpace
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {G : E → E} {h : ℝ → E} {ℓ a : E} {ρ K q B d δ : ℝ}

/-- The scalar remainder in MA L1636–1640. Profile.residual is instead
the vector-valued Euler expression. -/
def radialResidual (U : E → ℝ) (ℓ : E) (q : ℝ) (v : E) : ℝ :=
  U v - U 0 - ⟪ℓ,v⟫_ℝ - q/2 * ‖v‖^2

theorem radialResidual_deriv {v : E}
    (hu : HasFDerivAt U (innerSL ℝ (G v)) v) (ℓ : E) (q : ℝ) :
    HasFDerivAt (radialResidual U ℓ q) (innerSL ℝ (G v - ℓ - q • v)) v := by
  have ht := ((hu.sub_const (U 0)).sub (innerSL ℝ ℓ).hasFDerivAt).sub
    ((hasFDerivAt_id (𝕜 := ℝ) v).norm_sq.const_mul (q/2))
  have heq : innerSL ℝ (G v - ℓ - q • v) = innerSL ℝ (G v) - innerSL ℝ ℓ -
      (q/2) • (2 : ℕ) • (innerSL ℝ v) ∘L (ContinuousLinearMap.id ℝ E) := by
    ext y
    simp [two_smul]
    ring
  rw [heq]
  exact ht

/-- MA L1641. Exact vector identity for DR in the real inner product convention. -/
theorem radialResidual_euler {v : E} {z : ℝ}
    (hu : HasFDerivAt U (innerSL ℝ (G v)) v)
    (he : G v = ℓ + q • ((1+B) • v - B • (z • a))) :
    HasFDerivAt (radialResidual U ℓ q) (innerSL ℝ ((q*B) • (v - z • a))) v := by
  have ht := radialResidual_deriv hu ℓ q
  rw [he,add_sub_cancel_left,add_smul,one_smul,smul_sub,smul_add,smul_smul,smul_smul] at ht
  rw [smul_sub, show (q * B) • v - (q * B) • z • a =
      q • v + (q * B) • v - (q * B) • z • a - q • v by abel]
  exact ht

private theorem inner_op_bound (v : E) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ((innerSL ℝ).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))

/-- The bound on the derivative along the actual curve gives its oscillation.
No assumption on the value of h at zero is needed in this step. -/
theorem radialResidual_variation
    (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1, G (h z) = ℓ + q • ((1+B) • h z - B • (z • a)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ d)
    (hr : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • a‖ ≤ δ)
    (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖fderiv ℝ (radialResidual U ℓ q) (h z)‖ ≤ q*B*δ ∧
    |radialResidual U ℓ q (h z) - radialResidual U ℓ q (h 0)| ≤ q*B*δ*d := by
  let S := Icc (-1:ℝ) 1
  let T := fun y => innerSL ℝ ((q * B) • (h y - y • a))
  have hδ := (norm_nonneg _).trans (hr z hz)
  have hd₀ := (norm_nonneg _).trans (hd z hz)
  have hT (y) (hy : y ∈ S) : HasFDerivAt (radialResidual U ℓ q) (T y) (h y) :=
    radialResidual_euler (hDU _ (hb y hy)) (he y hy)
  have hnorm (y) (hy : y ∈ S) : ‖T y‖ ≤ q*B*δ := by
    refine (inner_op_bound _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq hB)]
    exact mul_le_mul_of_nonneg_left (hr y hy) (mul_nonneg hq hB)
  refine ⟨(hT z hz).fderiv ▸ hnorm z hz,?_⟩
  have hdR (y) (hy : y ∈ S) : HasDerivWithinAt (radialResidual U ℓ q ∘ h)
      (T y (deriv h y)) S y :=
    ((hT y hy).comp_hasDerivAt y (hc _ hy).hasDerivAt).hasDerivWithinAt
  have hbd (y) (hy : y ∈ S) : ‖T y (deriv h y)‖ ≤ q*B*δ*d :=
    ((T y).le_opNorm _).trans (mul_le_mul (hnorm y hy) (hd y hy) (norm_nonneg _) (by positivity))
  have h0 : (0:ℝ) ∈ S := by simp [S]
  have ht := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun y => T y (deriv h y)) hdR hbd h0 hz
  rw [sub_zero,Real.norm_eq_abs z,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) (abs_le.mpr hz))

/-- MA L1649–1657. The integration constant is controlled on the convex
intersection of two closed balls containing 0 and b. The Lipschitz bound
on G there suffices without a continuous second derivative. -/
theorem radialResidual_origin {b : E}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hb : ‖b‖ ≤ ρ) (he : G b = ℓ + q • ((1+B) • b)) (hr : ‖b‖ ≤ δ) :
    |radialResidual U ℓ q b| ≤ (q*B+K+q)*δ^2 := by
  let S := closedBall (0:E) ρ ∩ closedBall b δ
  have hρ := (norm_nonneg _).trans hb
  have hδ := (norm_nonneg _).trans hr
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have h0 : (0:E) ∈ S := ⟨mem_closedBall_self hρ,by simpa using hr⟩
  have h1 : b ∈ S := ⟨by simpa using hb,mem_closedBall_self hδ⟩
  have hd (x) (hx : x ∈ S) :
      HasFDerivWithinAt (radialResidual U ℓ q) (innerSL ℝ (G x - ℓ - q • x)) S x :=
    (radialResidual_deriv (hDU x (by simpa using hx.1)) ℓ q).hasFDerivWithinAt
  have hbound (x) (hx : x ∈ S) :
      ‖innerSL ℝ (G x - ℓ - q • x)‖ ≤ (q*B+K+q)*δ := by
    have hxb : ‖x-b‖ ≤ δ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx.2
    have heq : G x - ℓ - q • x = (q*B) • b + (G x - G b) - q • (x-b) := by
      rw [he,add_smul,one_smul,smul_add,smul_sub,smul_smul]
      abel
    have hg' := (hg x b (by simpa using hx.1) hb).trans (mul_le_mul_of_nonneg_left hxb hK)
    refine (inner_op_bound _).trans ?_
    rw [heq, add_mul,add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ hg')) ?_)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq hB)]
      exact mul_le_mul_of_nonneg_left hr (mul_nonneg hq hB)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left hxb hq
  have hm := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun x => innerSL ℝ (G x - ℓ - q • x)) hd hbound h0 h1
  have hz : radialResidual U ℓ q 0 = 0 := by simp [radialResidual]
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs] at hm
  rw [sq,← mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left hr (by positivity))

/-- Uniform scalar residual bound, including the off-centre quadratic term. -/
theorem radialResidual_bound
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1, G (h z) = ℓ + q • ((1+B) • h z - B • (z • a)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ d)
    (hr : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • a‖ ≤ δ)
    (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    |radialResidual U ℓ q (h z)| ≤ q*B*δ*d + (q*B+K+q)*δ^2 := by
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by simp
  have h1 := (radialResidual_variation hq hB hDU hb he hc hd hr z hz).2
  have h2 := radialResidual_origin (ℓ := ℓ) (δ := δ) hq hB hK hDU hg (hb 0 h0)
    (by simpa using he 0 h0) (by simpa using hr 0 h0)
  have ht := abs_sub_le (radialResidual U ℓ q (h z)) (radialResidual U ℓ q (h 0)) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add h1 h2)

end MAKH.Profile
