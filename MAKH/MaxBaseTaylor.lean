module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import MAKH.MaxBaseCore
public import MAKH.JetTaylor
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! Fréchet estimates for the centered normal-coordinate function in MA §3.1.
All derivative moduli may depend on the individual smooth function. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : E → ℝ} {C ρ K : ℝ}

def orbitGrad (U : E → ℝ) (v : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ U v)

theorem orbitGrad_inner (U : E → ℝ) (v w : E) : ⟪orbitGrad U v,w⟫_ℝ = fderiv ℝ U v w :=
  InnerProductSpace.toDual_symm_apply

theorem orbitGrad_smooth (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (orbitGrad U) := by
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff).comp
    (h.fderiv_right (by simp))

theorem orbitGrad_hasFDeriv (h : ContDiff ℝ ∞ U) (u : E) :
    HasFDerivAt U (innerSL ℝ (orbitGrad U u)) u := by
  rw [show innerSL ℝ (orbitGrad U u) = fderiv ℝ U u from
    ContinuousLinearMap.ext (orbitGrad_inner U u)]
  exact (h.differentiable (by simp) u).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem orbit_lip (h : ContDiff ℝ ∞ U)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ C)
    (u v : E) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖U u - U v‖ ≤ C * ‖u-v‖ :=
  (convex_closedBall (0:E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ => (h.differentiable (by simp) t).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht => hc t (mem_closedBall_zero_iff.mp ht))
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)

omit [FiniteDimensional ℝ E] in
theorem orbit_deriv_lip (h : ContDiff ℝ ∞ U)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C)
    (u v : E) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖fderiv ℝ U u - fderiv ℝ U v‖ ≤ C * ‖u-v‖ :=
  (convex_closedBall (0:E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ => ((h.fderiv_right (m:=1) (by simp)).differentiable
      (by simp) t).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht => hc t (mem_closedBall_zero_iff.mp ht))
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)

theorem orbit_grad_lip (h : ContDiff ℝ ∞ U)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C)
    (u v : E) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖orbitGrad U u - orbitGrad U v‖ ≤ C * ‖u-v‖ := by
  rw [orbitGrad, orbitGrad, ← map_sub, LinearIsometryEquiv.norm_map]
  exact orbit_deriv_lip h hc u v hu hv

theorem orbit_upper (h : ContDiff ℝ ∞ U) (hC : 0 ≤ C)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C)
    (v u : E) (hv : ‖v‖ ≤ ρ) (hu : ‖u‖ ≤ ρ) :
    U u ≤ U v + ⟪orbitGrad U v, u-v⟫_ℝ + 2*C / 2 * ‖u-v‖^2 := by
  let f := fun t => U t - fderiv ℝ U v t
  let s := closedBall (0:E) ρ ∩ closedBall v ‖u-v‖
  have hd : ∀ t ∈ s, HasFDerivWithinAt f (fderiv ℝ U t - fderiv ℝ U v) s t :=
    fun t _ => (((h.differentiable (by simp) t).hasFDerivAt).sub
        (fderiv ℝ U v).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ t ∈ s, ‖fderiv ℝ U t - fderiv ℝ U v‖ ≤ C * ‖u-v‖ := fun t ht =>
    (orbit_deriv_lip h hc t v (mem_closedBall_zero_iff.mp ht.1) hv).trans
      (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using ht.2) hC)
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hi := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (show v ∈ s from ⟨mem_closedBall_zero_iff.mpr hv,mem_closedBall_self (norm_nonneg _)⟩)
    (show u ∈ s from ⟨mem_closedBall_zero_iff.mpr hu,by simp [mem_closedBall,dist_eq_norm]⟩)
  rw [Real.norm_eq_abs] at hi
  rw [orbitGrad_inner,map_sub]
  dsimp only [f] at hi
  linarith only [(abs_le.mp hi).2]

theorem orbit_midpoint (h : ContDiff ℝ ∞ U) (hC : 0 ≤ C)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C)
    (u v : E) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    (U u + U v)/2 ≤ U (midpoint ℝ u v) + 2*C * ‖u-v‖^2 / 8 := by
  have hm := mem_closedBall_zero_iff.mp ((convex_closedBall (0:E) ρ).midpoint_mem
    (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv))
  have h₁ := orbit_upper h hC hc _ u hm hu
  have h₂ := orbit_upper h hC hc _ v hm hv
  rw [← dist_eq_norm, dist_left_midpoint, dist_eq_norm, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₁
  rw [← dist_eq_norm, dist_right_midpoint, dist_eq_norm, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₂
  have he : u - midpoint ℝ u v = -(v - midpoint ℝ u v) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [he, inner_neg_right] at h₁
  linarith only [h₁,h₂]

omit [FiniteDimensional ℝ E] in
theorem orbit_taylor (h : ContDiff ℝ ∞ U) (h0 : U 0 = 0)
    {v : E} (hC : 0 ≤ C)
    (hc : ∀ w, ‖w‖ ≤ 2*‖v‖ → ‖Jet.d2 U w - Jet.d2 U 0‖ ≤ C) :
    |U v - (fderiv ℝ U 0 v + Jet.d2 U 0 v v / 2)| ≤ 4*C*‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv,h0]
  have hv' := norm_pos_iff.mpr hv
  have ht := Jet.taylor_error (x:=(0:E)) (s:=2*‖v‖) (by positivity) hC
    (fun _ _ => (h.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt)
    (fun w hw => hc w (mem_ball_zero_iff.mp hw).le) v
    (mem_ball_zero_iff.mpr (by linarith))
  simp only [Jet.poly,h0,zero_add,sub_zero] at ht
  linarith only [ht]

omit [FiniteDimensional ℝ E] in
theorem orbit_cubic (h : ContDiff ℝ ∞ U) (h0 : U 0 = 0)
    {e : E} (he : ‖e‖ = 1) (hK : Jet.d2 U 0 e e = K) :
    ∃ b M d : ℝ, 0 ≤ M ∧ 0 < d ∧
      ∀ s : ℝ, |s| ≤ d → b*s + (K/2 - M*|s|)*s^2 ≤ U (s • e) := by
  have hd : DifferentiableAt ℝ (Jet.d2 U) 0 :=
    (((h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).differentiable
      (by simp) _)
  obtain ⟨C,hC⟩ := (DifferentiableAt.isBigO_sub (𝕜:=ℝ) (f:=Jet.d2 U) (x₀:=0) hd).bound
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨fderiv ℝ U 0 e,8*|C|,δ/4,by positivity,by positivity,?_⟩
  intro s hs
  have he' : ‖s • e‖ = |s| := by simp [norm_smul,he]
  have hc (w : E) (hw : ‖w‖ ≤ 2*‖s • e‖) :
      ‖Jet.d2 U w - Jet.d2 U 0‖ ≤ |C| * (2*|s|) := by
    rw [he'] at hw
    have hu := @hδ' w (mem_ball_zero_iff.mpr (by linarith))
    change ‖Jet.d2 U w - Jet.d2 U 0‖ ≤ C * ‖w - 0‖ at hu
    rw [sub_zero] at hu
    exact hu.trans (mul_le_mul (le_abs_self C) hw (norm_nonneg _) (abs_nonneg _))
  have hu := orbit_taylor h h0 (by positivity) hc
  rw [he',sq_abs,map_smul,map_smul,map_smul,_root_.smul_apply,hK] at hu
  simp only [smul_eq_mul] at hu
  linarith only [(abs_le.mp hu).1]

theorem orbit_grad_remainder (h : ContDiff ℝ ∞ U)
    {v : E} (hc : ∀ w, ‖w‖ ≤ ‖v‖ → ‖Jet.d2 U w - Jet.d2 U 0‖ ≤ C) :
    ‖orbitGrad U v - orbitGrad U 0 -
      (InnerProductSpace.toDual ℝ E).symm (Jet.d2 U 0 v)‖ ≤ C * ‖v‖ := by
  let f := fun t => fderiv ℝ U t - Jet.d2 U 0 t
  have hd (t : E) (_ : t ∈ closedBall (0:E) ‖v‖) :
      HasFDerivWithinAt f (Jet.d2 U t - Jet.d2 U 0) (closedBall (0:E) ‖v‖) t :=
    ((((h.fderiv_right (m:=1) (by simp)).differentiable (by simp) t).hasFDerivAt).sub
      (Jet.d2 U 0).hasFDerivAt).hasFDerivWithinAt
  have he := (convex_closedBall (0:E) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun t ht => hc t (mem_closedBall_zero_iff.mp ht)) (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_zero_iff.mpr (le_refl ‖v‖))
  rw [orbitGrad, orbitGrad, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, sub_right_comm]
  simpa only [f,map_zero,sub_zero] using he

end MAKH.Profile
