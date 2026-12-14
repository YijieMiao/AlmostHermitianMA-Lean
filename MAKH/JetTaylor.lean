module

public import MAKH.Jet

@[expose] public section

/-! Taylor approximation and the central difference estimate in MA §4.
All norms on bilinear maps are iterated operator norms. -/

noncomputable section
open Filter Metric Set Topology
open scoped ContDiff
namespace MAKH.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def d2 (u : E → ℝ) := fderiv ℝ (fderiv ℝ u)

theorem taylor_error {u : E → ℝ} {x : E} {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε)
    (hu : ∀ y ∈ ball x s, ContDiffAt ℝ 2 u y)
    (h : ∀ y ∈ ball x s, ‖d2 u y - d2 u x‖ ≤ ε) (z : E) (hz : z ∈ ball x s) :
    |u z - poly x (u x) (fderiv ℝ u x) (d2 u x) z| ≤ ε * s^2 := by
  let L := fderiv ℝ u x
  let A := d2 u x
  let P := poly x (u x) L A
  have hx : x ∈ ball x s := mem_ball_self hs
  have hsym : ∀ v w, A v w = A w v := (hu x hx).isSymmSndFDerivAt (by simp)
  have he (y) (hy : y ∈ ball x s) : ‖fderiv ℝ u y - (L + A (y-x))‖ ≤ ε*s := by
    let f := fun t => fderiv ℝ u t - (L + A (t-x))
    have hf (t) (ht : t ∈ ball x s) :
        HasFDerivWithinAt f (d2 u t - d2 u x) (ball x s) t := by
      have h1 := ((hu t ht).fderiv_right (m:=1) le_rfl).differentiableAt (by simp)
      exact (h1.hasFDerivAt.sub ((A.hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const x)).const_add L)).hasFDerivWithinAt
    have hh := (convex_ball x s).norm_image_sub_le_of_norm_hasFDerivWithin_le hf h hx hy
    have hz' : f x = 0 := by simp [f,L]
    rw [hz',sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using
      (mem_ball.mp hy).le) hε)
  have hd (t) (ht : t ∈ ball x s) :
      HasFDerivWithinAt (u-P) (fderiv ℝ u t - (L + A (t-x))) (ball x s) t :=
    (((hu t ht).differentiableAt (by simp)).hasFDerivAt.sub
      (poly_deriv x (u x) L A hsym t)).hasFDerivWithinAt
  have hh := (convex_ball x s).norm_image_sub_le_of_norm_hasFDerivWithin_le hd he hx hz
  have hz' : (u-P) x = 0 := by simp [P,poly]
  rw [hz',sub_zero,Real.norm_eq_abs] at hh
  rw [sq,←mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using
    (mem_ball.mp hz).le) (mul_nonneg hε hs.le))

theorem central_bound {x p q : E} {c d s a : ℝ} {L M : E →L[ℝ] ℝ}
    {A B : E →L[ℝ] E →L[ℝ] ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball x (s/2), |poly p c L A z - poly q d M B z| ≤ a*s^2)
    (v : E) (hv : ‖v‖ ≤ 1) : |(A-B) v v| ≤ 64*a := by
  have hn : ‖(s/4) • v‖ < s/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s/4)]
    nlinarith
  have h1 := abs_le.mp (h (x + (s/4) • v) (by simpa [mem_ball,dist_eq_norm] using hn))
  have h2 := abs_le.mp (h (x - (s/4) • v) (by simpa [mem_ball,dist_eq_norm] using hn))
  have h3 := abs_le.mp (h x (mem_ball_self (by positivity)))
  have e1 := poly_centered p c L A x v (s/4)
  have e2 := poly_centered q d M B x v (s/4)
  simp only [_root_.sub_apply]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (s/4)^2)).mp
  rw [← abs_of_nonneg (sq_nonneg (s/4)),←abs_mul,abs_of_nonneg (sq_nonneg (s/4))]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bilinear_bound {A : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ v w, A v w = A w v) (h : ∀ v, ‖v‖ ≤ 1 → |A v v| ≤ C) :
    ‖A‖ ≤ 2*C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  have h1 := h ((2:ℝ)⁻¹ • (x+y)) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith [norm_add_le x y])
  have h2 := h ((2:ℝ)⁻¹ • (x-y)) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    linarith [norm_sub_le x y])
  simp only [map_smul,map_add,map_sub,_root_.smul_apply,_root_.add_apply,_root_.sub_apply,
    smul_eq_mul,hs y x,abs_le] at h1 h2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end MAKH.Jet
