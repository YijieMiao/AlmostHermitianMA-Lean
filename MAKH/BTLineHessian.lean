module

public import MAKH.BTLinePoly

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

set_option maxHeartbeats 460000

/-- A C² function satisfying the line submean inequality at arbitrarily
small scales in each direction has semipositive complex Hessian. -/
theorem hessian_of_submean (J : E →L[ℝ] E) (hu : ContDiff ℝ 2 u) (x X : E)
    (hs : ∀ᶠ t : ℝ in 𝓝 0,
      u x ≤ ∫ a : Circle, u (x + spin J a (t • X)) ∂angular) :
    0 ≤ Jet.d2 u x X X + Jet.d2 u x (J X) (J X) := by
  by_contra! hn
  let A := Jet.d2 u x
  let C := ‖X‖ + ‖J X‖ + 1
  let D := A X X + A (J X) (J X)
  have hC : 0 < C := by unfold C; positivity
  have hD : D < 0 := hn
  let ε := -D / (8*C^2)
  have he : 0 < ε := div_pos (neg_pos.mpr hD) (by positivity)
  have hc : Continuous (Jet.d2 u) := (hu.fderiv_right (m:=1) le_rfl).continuous_fderiv one_ne_zero
  obtain ⟨d,hd,hd'⟩ := (Metric.continuousAt_iff (f:=Jet.d2 u)).mp (hc.continuousAt (x:=x)) ε he
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t*C < d :=
    (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (show (0:ℝ)*C < d by simpa using hd))
  obtain ⟨t,ht₀,h₁,h₂⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ)).and ((ht.and hs).filter_mono nhdsWithin_le_nhds)).exists
  have ht' : 0 < t := ht₀
  have htc := mul_pos ht' hC
  let P := Jet.poly x (u x) (fderiv ℝ u x) A
  let f := fun a : Circle => x + spin J a (t • X)
  have hf : Continuous f := continuous_const.add
    ((spin_continuous J).comp (continuous_const.prodMk continuous_id))
  have hP : Continuous P := by unfold P Jet.poly; fun_prop
  have hle (a : Circle) : u (f a) ≤ P (f a) + ε * (t*C)^2 := by
    have hm : f a ∈ ball x (t*C) := by
      rw [mem_ball,dist_eq_norm]
      unfold f
      rw [add_sub_cancel_left,spin_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
      exact (mul_lt_mul_iff_right₀ ht').mpr
        ((spin_bound J a.norm_coe.le X).trans_lt (lt_add_one _))
    have H := Jet.taylor_error htc he.le (fun y _ => hu.contDiffAt)
      (fun y hy => by
        have h := (hd' ((mem_ball.mp hy).trans h₁)).le
        exact (dist_eq_norm (Jet.d2 u y) (Jet.d2 u x)).ge.trans h) (f a) hm
    exact sub_le_iff_le_add'.mp (abs_le.mp H).2
  have hi : Integrable (fun a : Circle => P (f a)) angular :=
    (hP.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun a : Circle => u (f a)) angular :=
    (hu.continuous.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := h₂.trans (integral_mono hi' (hi.add (integrable_const (ε * (t*C)^2))) hle)
  change u x ≤ (∫ a, P (f a) + ε * (t*C)^2 ∂angular) at h
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have ha := mean_poly J x (t • X) (u x) (fderiv ℝ u x) A
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ha
  rw [show (∫ a, P (f a) ∂angular) = _ from ha] at h
  have hh : ε * (t*C)^2 = -D * t^2 / 8 := by unfold ε; field_simp
  rw [hh] at h
  have hv := mul_neg_of_neg_of_pos hD (sq_pos_of_pos ht')
  unfold D at h hv
  linarith

end MAKH.BT
