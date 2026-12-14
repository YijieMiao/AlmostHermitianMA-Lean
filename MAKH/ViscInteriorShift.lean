module

public import MAKH.ViscInteriorMixed
public import MAKH.ViscInteriorPeak

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {w u : V → ℝ} {x h : V} {ε M Q : ℝ}

def energy (w u : V → ℝ) (ε : ℝ) (x h : V) :=
  couple (w (x+h)) (w (x-h)) - u x - ε

private theorem derivative_at_peak (hw : ContDiff ℝ 2 w)
    (hh : h ∈ ball (0:V) (1/8))
    (he : energy w u ε x h * (depth x)^2 = Q*‖h‖^2)
    (hb : ∀ k ∈ closedBall (0:V) (1/8), energy w u ε x k * (depth x)^2 ≤ Q*‖k‖^2) :
    let A := fderiv ℝ w (x+h) h
    let B := fderiv ℝ w (x-h) h
    ((A-B)/2 + (w (x+h)-w (x-h))/16 * (A+B)) * (depth x)^2 = 2*Q*‖h‖^2 := by
  let f := fun k => w (x+k)
  let g := fun k => w (x-k)
  have hf : HasFDerivAt f (fderiv ℝ w (x+h)) h := by
    simpa only [Function.comp_apply,ContinuousLinearMap.comp_id,id_eq,f] using!
      (((hw.differentiable (by simp)) (x+h)).hasFDerivAt.comp h ((hasFDerivAt_id h).const_add x))
  have hg : HasFDerivAt g (-fderiv ℝ w (x-h)) h := by
    simpa only [Function.comp_apply,ContinuousLinearMap.comp_neg,ContinuousLinearMap.comp_id,
      id_eq,g] using! (((hw.differentiable (by simp)) (x-h)).hasFDerivAt.comp h
        ((hasFDerivAt_id h).const_sub x))
  have hm := ((hf.const_smul (1/2:ℝ)).add (hg.const_smul (1/2:ℝ))).add
    (((hf.sub hg).mul (hf.sub hg)).const_smul (1/32:ℝ))
  have ht := (((hm.sub_const (u x)).sub_const ε).const_mul ((depth x)^2)).sub
    ((hasFDerivAt_id h).norm_sq.const_mul Q)
  let F := fun k => (depth x)^2 * (mixed f g k - u x - ε) - Q*‖k‖^2
  have hmax : IsLocalMax F h := by
    filter_upwards [closedBall_mem_nhds_of_mem hh] with k hk
    change F k ≤ F h
    simp only [F,mixed_apply,f,g]
    change (depth x)^2 * energy w u ε x k - _ ≤ (depth x)^2 * energy w u ε x h - _
    linarith only [hb _ hk,he]
  have hd := congrArg (fun D : V →L[ℝ] ℝ => D h)
    (show fderiv ℝ F h = _ from ht.fderiv)
  rw [hmax.fderiv_eq_zero] at hd
  simp only [_root_.zero_apply,_root_.smul_apply,_root_.sub_apply,_root_.add_apply,
    _root_.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,real_inner_self_eq_norm_sq,id_eq,two_smul,smul_eq_mul,Pi.sub_apply,f,g] at hd
  dsimp only
  linarith only [hd]

private theorem shift_scalar {a b z r D : ℝ} (hr : 0 ≤ r) (hm : 0 < M)
    (ha : |a| ≤ M*r) (hb : |b| ≤ M*r) (hz : |z| ≤ M*(2*r))
    (hd : 0 < D) (hd' : D ≤ 1) (hq : M^2 < Q)
    (he : ((a-b)/2 + z/16 * (a+b)) * D^2 = 2*Q*r^2) :
    Q*r^2 ≤ (a-b)*D^2 := by
  have hab : |a+b| ≤ M*(2*r) :=
    (abs_add_le a b).trans (by linarith only [ha,hb])
  have hh := mul_le_mul hz hab (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hh
  have h : z*(a+b)*D^2 ≤ 4*M^2*r^2 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hh) (sq_nonneg _)).trans
      ((mul_le_of_le_one_right (by positivity)
        (show D^2 ≤ 1 by nlinarith only [hd,hd'])).trans_eq (by ring))
  linarith only [he,h,mul_le_mul_of_nonneg_right hq.le (sq_nonneg r),
    mul_nonneg (sq_nonneg M) (sq_nonneg r)]

/-- Moving the shift at a positive weighted peak forces a large directional
derivative of the difference, independently of the error in the approximation. -/
theorem shift_lower (hw : ContDiff ℝ 2 w) (hm : 0 < M)
    (hlip : ∀ x y, |w x-w y| ≤ M * ‖x-y‖)
    (hgrad : ∀ x, ‖fderiv ℝ w x‖ ≤ M)
    (hx : x ∈ ball (0:V) (1/4)) (hh : h ∈ ball (0:V) (1/8))
    (hq : M^2 < Q) (he : energy w u ε x h * (depth x)^2 = Q*‖h‖^2)
    (hb : ∀ k ∈ closedBall (0:V) (1/8), energy w u ε x k * (depth x)^2 ≤ Q*‖k‖^2) :
    Q*‖h‖^2 ≤ (fderiv ℝ ((fun z => w (h+z)) - (fun z => w (-h+z))) x h) * (depth x)^2 := by
  have hd (p : V) : DifferentiableAt ℝ (fun z => w (p+z)) x :=
    ((hw.differentiable (by simp)) (p+x)).comp (f := fun z => p+z) x (by fun_prop)
  have hv (z) : |fderiv ℝ w z h| ≤ M * ‖h‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ w z).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hgrad z) (norm_nonneg _))
  have hz : |w (x+h)-w (x-h)| ≤ M*(2*‖h‖) := by
    have h₁ := hlip (x+h) (x-h)
    rw [show x+h-(x-h) = (2:ℝ) • h by rw [two_smul];abel,norm_smul,
      Real.norm_eq_abs,abs_of_pos (two_pos (α := ℝ))] at h₁
    exact h₁
  rw [fderiv_sub (hd h) (hd (-h)),fderiv_comp_add_left,fderiv_comp_add_left,
    _root_.sub_apply,add_comm h x,add_comm (-h) x,← sub_eq_add_neg]
  exact shift_scalar (norm_nonneg _) hm (hv _) (hv _) hz (depth_pos hx) (depth_le_one x) hq
    (derivative_at_peak hw hh he hb)

end MAKH.ViscInterior
