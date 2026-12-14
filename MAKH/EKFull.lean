module

public import MAKH.EKInterior

@[expose] public section

noncomputable section

open Matrix Set Metric MAKH.Perron
namespace MAKH.Frozen

universe w

/-- First-order Taylor estimate at zero, followed by transport of the
derivative along the convex half-ball. -/
theorem interior_gradient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℝ} {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hb : ∀ y ∈ closedBall (0:V) 1, |u y| ≤ a)
    (hu : ∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 u y)
    (hh : ∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 u y‖ ≤ M)
    (x : V) (hx : x ∈ ball (0:V) (1/2)) :
    ‖fderiv ℝ u x‖ ≤ 8*a + M := by
  let T := fderiv ℝ u 0
  have hz : (0:V) ∈ ball (0:V) (1/2) := mem_ball_self (by norm_num)
  have hd (y) (hy : y ∈ ball (0:V) (1/2)) :
      HasFDerivWithinAt (fderiv ℝ u) (Jet.d2 u y) (ball 0 (1/2)) y :=
    (((hu y hy).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have he (y) (hy : y ∈ ball (0:V) (1/2)) : ‖fderiv ℝ u y - T‖ ≤ M/2 := by
    have h := (convex_ball 0 (1/2:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hh hz hy
    rw [sub_zero] at h
    exact h.trans (by nlinarith only [hM,mem_ball_zero_iff.mp hy])
  let f := fun y ↦ u y - T y
  have hf (y) (hy : y ∈ ball (0:V) (1/2)) :
      HasFDerivWithinAt f (fderiv ℝ u y - T) (ball 0 (1/2)) y :=
    (((hu y hy).differentiableAt (by simp)).hasFDerivAt.sub T.hasFDerivAt).hasFDerivWithinAt
  have ht : ‖T‖ ≤ 8*a + M/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hn : ‖(1/4:ℝ) • v‖ = 1/4 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4),hv,mul_one]
    have hy := mem_ball_zero_iff.mpr (show ‖(1/4:ℝ) • v‖ < 1/2 by linarith)
    have h := (convex_ball 0 (1/2:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hf he hz hy
    simp only [f,map_zero,sub_zero,map_smul,smul_eq_mul,Real.norm_eq_abs,hn] at h
    have h0 := abs_le.mp (hb 0 (mem_closedBall_self zero_le_one))
    have h1 := abs_le.mp (hb _ (mem_closedBall_zero_iff.mpr (show ‖(1/4:ℝ) • v‖ ≤ 1 by linarith)))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h,h0,h1])
  linarith only [norm_sub_norm_le (fderiv ℝ u x) T,he x hx,ht]

variable {d : Type w} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ


/-- Classical interior estimate with arbitrary amplitude, including zero. -/
theorem classical_ek_amplitude {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : E → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ closedBall (0:E) 1, |u y| ≤ a) →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
        ∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,hk⟩ := classical_ek_interior (d:=d) hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro G hG u a ha hb hu
  rcases ha.eq_or_lt with hz|hp
  · have hzero (y) (hy : y ∈ closedBall (0:E) 1) : u y = 0 :=
      abs_eq_zero.mp (le_antisymm ((hb y hy).trans_eq hz.symm) (abs_nonneg _))
    have hess (y) (hy : y ∈ ball (0:E) (1/2)) :=
      zero_hessian hzero (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy)
    have hn (Y : Type w) [NormedAddCommGroup Y] : ‖(0:Y)‖ = 0 := norm_zero
    intro y hy
    constructor
    · rw [hess y hy,hn (E →L[ℝ] E →L[ℝ] ℝ),← hz,mul_zero]
    intro z hz'
    rw [hess y hy,hess z hz',sub_zero,hn (E →L[ℝ] E →L[ℝ] ℝ),← hz,mul_zero,zero_mul]
  have hG' := rescale_operator hG 0 hp
  have hw := hk _ hG' (a⁻¹ • u) (by
    intro y hy
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hb y hy) (by
    intro x hx
    refine ⟨(hu x hx).1.const_smul a⁻¹,?_⟩
    rw [hessian_smul,smul_inv_smul₀ hp.ne',zero_add,(hu x hx).2,hG.1]
    norm_num)
  have normeq (x) : Jet.d2 u x = a • Jet.d2 (a⁻¹ • u) x := by
    rw [amplitude_hessian,smul_inv_smul₀ hp.ne']
  have hh (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Y) :
      ‖a • z‖ = a * ‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  have hh₂ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x y : Y) :
      ‖a • x - a • y‖ = a * ‖x-y‖ := by rw [← smul_sub,hh Y]
  intro y hy
  constructor
  · rw [normeq y,hh (E →L[ℝ] E →L[ℝ] ℝ),mul_comm D]
    exact mul_le_mul_of_nonneg_left (hw y hy).1 hp.le
  intro z hz
  rw [normeq y,normeq z,hh₂ (E →L[ℝ] E →L[ℝ] ℝ),mul_comm D,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hw y hy).2 z hz) hp.le

/-- Uniform bounds for all four terms of the interior C² Hölder norm. -/
theorem classical_ek_full {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : E → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ closedBall (0:E) 1, |u y| ≤ a) →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
        ∀ y ∈ ball (0:E) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,hk⟩ := classical_ek_amplitude (d:=d) hl hL
  refine ⟨8+D,ν,by positivity,hν,?_⟩
  intro G hG u a ha hb hu y hy
  have h := hk G hG u a ha hb hu
  have hin : ball (0:E) (1/2) ⊆ ball (0:E) 1 := ball_subset_ball (by norm_num)
  have hg := interior_gradient ha (mul_nonneg hD.le ha) hb (fun x hx ↦ (hu x (hin hx)).1)
    (fun x hx ↦ (h x hx).1) y hy
  have hle := mul_le_mul_of_nonneg_right (by linarith : D ≤ 8+D) ha
  refine ⟨(hb y (ball_subset_closedBall (hin hy))).trans
    (le_mul_of_one_le_left ha (by linarith)),by rw [add_mul]; exact hg,
    (h y hy).1.trans hle,?_⟩
  intro z hz
  exact ((h y hy).2 z hz).trans (mul_le_mul_of_nonneg_right hle (by positivity))

end MAKH.Frozen
