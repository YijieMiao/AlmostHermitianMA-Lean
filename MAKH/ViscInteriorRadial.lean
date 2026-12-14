module

public import MAKH.ViscInteriorCompare

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Filter Topology
open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second derivative in the moving endpoint. -/
theorem d2_affine (x : V) (y : E) (M : E →L[ℝ] V) {P : V → ℝ}
    (hP : ContDiffAt ℝ 2 P x) (v : E) :
    Jet.d2 (fun t => P (x + M (t-y))) y v v = Jet.d2 P x (M v) (M v) := by
  let S := fun t => x + M (t-y)
  have he (t : E) : HasFDerivAt S M t := by
    simpa only [S,Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using
      ((M.hasFDerivAt.comp t ((hasFDerivAt_id t).sub_const y)).const_add x)
  have h0 : S y = x := by simp [S]
  have hc : ContDiffAt ℝ 2 P (S y) := by rwa [h0]
  have hf : fderiv ℝ (P ∘ S) =ᶠ[𝓝 y] fun z => (fderiv ℝ P (S z)).comp M := by
    filter_upwards [(he y).continuousAt.eventually (hc.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (he z)).fderiv
  let L := (ContinuousLinearMap.compL ℝ E V ℝ).flip M
  have hd := L.hasFDerivAt.comp y
    (((hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp y (he y))
  change fderiv ℝ (fderiv ℝ (P ∘ S)) y v v = _
  rw [hf.fderiv_eq]
  change fderiv ℝ (L ∘ (fderiv ℝ P ∘ S)) y v v = _
  rw [hd.fderiv]
  change Jet.d2 P (S y) (M v) (M v) = _
  rw [h0]

theorem d2_sub {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (z : V) :
    Jet.d2 (u-v) x z z = Jet.d2 u x z z - Jet.d2 v x z z := by
  have h := remainder_hessian (s := 1) one_pos u v x (by simpa) (by simpa)
  simp only [one_smul,one_pow,div_one] at h
  change Jet.d2 (u-v) x = _ at h
  rw [h]
  rfl

theorem d2_quad (p : V) (a : ℝ) (x z : V) :
    Jet.d2 (Perron.quad p a) x z z = 2*a*‖z‖^2 := by
  let A : V →L[ℝ] V →L[ℝ] ℝ := (2*a) • innerSL ℝ
  have hA (u z) : A u z = A z u := by
    change (2*a) * ⟪u,z⟫ = (2*a) * ⟪z,u⟫
    rw [real_inner_comm]
  have he : Perron.quad p a = Jet.poly p 0 0 A := by
    funext y
    simp only [Perron.quad,Jet.poly,zero_apply,zero_add]
    change _ = 2*a*⟪y-p,y-p⟫ / 2
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [he,Jet.d2,Jet.poly_hessian _ _ _ _ hA]
  change 2*a*⟪z,z⟫ = _
  rw [real_inner_self_eq_norm_sq]

/-- The radial penalty is concave along its radial lines. Only the
radial derivative will be needed, even in high dimensions. -/
def radial (K : ℝ) (x : V) := K * (‖x‖ - ‖x‖^2/4)

omit [InnerProductSpace ℝ V] in
theorem radial_continuous (K : ℝ) : Continuous (radial (V := V) K) := by
  unfold radial
  fun_prop

theorem radial_smooth (K : ℝ) {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (radial K) x :=
  contDiffAt_const.mul (((contDiffAt_id.norm ℝ hx)).sub
    ((contDiffAt_id.norm_sq ℝ).div_const _))

theorem radial_d2 (K : ℝ) {x : V} (hx : x ≠ 0) :
    Jet.d2 (radial K) x x x = -K * ‖x‖^2 / 2 := by
  let M : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let a := K * (‖x‖ - ‖x‖^2/2)
  let b := -K * ‖x‖^2 / 2
  let L := a • ContinuousLinearMap.id ℝ ℝ
  let B := b • ContinuousLinearMap.mul ℝ ℝ
  have hB (v w) : B v w = B w v := by
    change b * (v*w) = b * (w*v)
    rw [mul_comm v]
  have he : (fun t => radial K (x + M (t-0))) =ᶠ[𝓝 (0:ℝ)]
      Jet.poly 0 (radial K x) L B := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    change radial K (x + (t-0) • x) =
      radial K x + a * (t-0) + b * ((t-0)*(t-0)) / 2
    rw [show x+(t-0) • x = (1+t) • x by simp [add_smul]]
    simp only [a,b,radial,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+t)]
    ring
  have hc := d2_affine x 0 M (radial_smooth K hx) 1
  rw [Jet.d2,(he.fderiv (𝕜 := ℝ)).fderiv_eq,Jet.poly_hessian _ _ _ _ hB,
    show M 1 = x by simp [M]] at hc
  rw [← hc]
  change b*(1*1) = b
  ring

end MAKH.ViscInterior
