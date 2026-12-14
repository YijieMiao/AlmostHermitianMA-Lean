module

public import MAKH.ViscInteriorPeak

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Set Matrix Metric Filter Topology
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d]

private theorem scalar_barrier {D E z a c : ℝ} (hd : 0 < D) (hd' : D ≤ 1)
    (_he : 0 < E) (he' : |D-E| ≤ D/2)
    (hz : (D-E)^2 ≤ z^2) (ha : D-E = 2*a + z^2) (hc : 0 ≤ c) :
    c*D^2 ≤ (c + 4*c/D*a + 36*c/D^2*z^2/2)*E^2 := by
  let s := (D-E)/D
  have hs : |s| ≤ 1/2 := by
    unfold s
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  have hpoly : 1 ≤ (1+2*s+16*s^2)*(1-s)^2 := by
    have h₁ : 0 ≤ 16*(1-s)^2 - (3-2*s) := by
      obtain ⟨a,b⟩ := abs_le.mp hs
      nlinarith only [a,b,sq_nonneg (s-1/2)]
    linarith only [mul_nonneg (sq_nonneg s) h₁]
  have hu : c*D^2 ≤ c*(1+2*s+16*s^2)*E^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hc (sq_nonneg D))
    rw [mul_one] at h₁
    refine h₁.trans_eq ?_
    unfold s
    field_simp
    ring
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg E)
  have h₁ : 1+2*s+16*s^2 ≤ 1 + 4/D*a + 18/D^2*z^2 := by
    unfold s
    field_simp
    linarith only [hz,congrArg (fun t => t*D) ha,
      mul_le_mul_of_nonneg_left hd' (sq_nonneg z)]
  exact (mul_le_mul_of_nonneg_left h₁ hc).trans_eq (by ring)

omit [InnerProductSpace ℝ V] in
private theorem depth_diff {x y : V} (hx : x ∈ ball (0:V) (1/4)) (hy : y ∈ ball (0:V) (1/4)) :
    (depth x-depth y)^2 ≤ ‖y-x‖^2 := by
  have h : |depth x - depth y| ≤ ‖y-x‖ := by
    rw [show depth x - depth y = (‖y‖-‖x‖)*(‖y‖+‖x‖) by unfold depth;ring,
      abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (by linarith only [mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy])).trans
      (abs_norm_sub_norm_le y x)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- A quadratic upper support for the inverse square of the depth.
Only its Hessian at the contact point enters the viscosity inequality. -/
theorem depth_barrier (e : OrthonormalBasis d ℝ V) {x : V}
    (hx : x ∈ ball (0:V) (1/4)) {T : ℝ} (ht : 0 ≤ T) :
    ∃ P : V → ℝ, ContDiff ℝ 2 P ∧
      hessian e P x = (36*T/(depth x)^4) • 1 ∧
      P x * (depth x)^2 = T ∧ ∀ᶠ y in 𝓝 x, T ≤ P y * (depth y)^2 := by
  let D := depth x
  have hd : 0 < D := depth_pos hx
  let c := T/D^2
  have hc : 0 ≤ c := by unfold c;positivity
  have hct : c * D^2 = T := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
  let J := (4*c/D) • (innerSL ℝ x)
  let B : V →L[ℝ] V →L[ℝ] ℝ := (36*c/D^2) • innerSL ℝ
  let P := Jet.poly x c J B
  have hs (u z : V) : B u z = B z u := by
    change (36*c/D^2)*⟪u,z⟫ = (36*c/D^2)*⟪z,u⟫
    rw [real_inner_comm]
  refine ⟨P,by unfold P Jet.poly;fun_prop,?_,?_,?_⟩
  · unfold P
    rw [hessian,Jet.poly_hessian _ _ _ _ hs]
    have he : 36*c/D^2 = 36*T/(depth x)^4 := by
      change 36*(T/D^2)/D^2 = 36*T/D^4
      ring
    ext i j
    change (36*c/D^2)*⟪e i,e j⟫ = (36*T/(depth x)^4)*((1:Matrix d d ℝ) i j)
    rw [he,orthonormal_iff_ite.mp e.orthonormal,Matrix.one_apply]
  · simpa [P,Jet.poly] using hct
  · have hdc : Continuous (fun y : V => |D-depth y|) := by unfold depth;fun_prop
    have hne : |D-depth x| < D/2 := by
      change |D-D| < D/2
      simpa using half_pos hd
    filter_upwards [hdc.continuousAt.eventually (gt_mem_nhds hne),
      isOpen_ball.mem_nhds hx] with y hy hy'
    have he : D - depth y = 2*⟪x,y-x⟫ + ‖y-x‖^2 := by
      have h := norm_add_sq_real x (y-x)
      rw [add_sub_cancel] at h
      unfold D depth
      linarith
    conv_lhs => rw [← hct]
    change c*D^2 ≤ (c+4*c/D*⟪x,y-x⟫ + (36*c/D^2)*⟪y-x,y-x⟫/2)*(depth y)^2
    rw [real_inner_self_eq_norm_sq]
    exact scalar_barrier hd (depth_le_one _) (depth_pos hy') hy.le (depth_diff hx hy') he hc

end MAKH.ViscInterior
