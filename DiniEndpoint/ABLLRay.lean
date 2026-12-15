module

public import DiniEndpoint.ABLift

/-!
# Perturbed Rayleigh quotients

We test the shifted symmetric form on an affine vector field and normalize
pointwise. Only this test, rather than differentiability of the full spectral
decomposition, is needed at a multiple top eigenvalue.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff

namespace MAKH.AB.Largest
set_option maxHeartbeats 1000000

private theorem affine_jet {f h l : ℝ → ℝ}
    (hh : ContDiffAt ℝ 2 h 0) (hl : ContDiffAt ℝ 2 l 0)
    (he : ∀ t, f t = h t + t * l t) :
    deriv f 0 = deriv h 0 + l 0 ∧
    deriv (deriv f) 0 = deriv (deriv h) 0 + 2 * deriv l 0 := by
  have e : deriv f =ᶠ[𝓝 0] fun t => deriv h t + (l t + t * deriv l t) := by
    filter_upwards [hh.eventually (by simp), hl.eventually (by simp)] with t ht hu
    have hd := (ht.differentiableAt (by simp)).hasDerivAt.add
      ((hasDerivAt_id' t).mul (hu.differentiableAt (by simp)).hasDerivAt)
    rw [show f = fun t => h t + t * l t from funext he]
    simpa only [one_mul] using! hd.deriv
  have hh' := ((hh.derivWithin (m:=1) (by decide)).differentiableAt (by simp)).hasDerivAt
  have hl' := ((hl.derivWithin (m:=1) (by decide)).differentiableAt (by simp)).hasDerivAt
  have hd := hh'.add ((hl.differentiableAt (by simp)).hasDerivAt.add
    ((hasDerivAt_id' 0).mul hl'))
  constructor
  · simpa only [zero_mul,add_zero] using e.eq_of_nhds
  · rw [e.deriv_eq]
    refine hd.deriv.trans ?_
    ring

theorem log_jet {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hp : 0 < f 0) :
    deriv (fun t => Real.log (f t)) 0 = deriv f 0 / f 0 ∧
    deriv (deriv (fun t => Real.log (f t))) 0 =
      deriv (deriv f) 0 / f 0 - (deriv f 0)^2 / (f 0)^2 := by
  have e : deriv (fun t => Real.log (f t)) =ᶠ[𝓝 0] fun t => deriv f t / f t := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht hu
    exact ((ht.differentiableAt (by simp)).hasDerivAt.log (ne_of_gt hu)).deriv
  have hh := ((hf.derivWithin (m:=1) (by decide)).differentiableAt (by simp)).hasDerivAt
  refine ⟨e.eq_of_nhds,?_⟩
  rw [e.deriv_eq,(hh.fun_div (hf.differentiableAt (by simp)).hasDerivAt hp.ne').deriv]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E} {D : E →L[ℝ] E}

/-- A scalar lower support obtained by subtracting the squared transverse
component before normalizing the trial vector. -/
def lower (A : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E) (D : E →L[ℝ] E) (a : E) :=
  (A a (V + D a) (V + D a) - ‖D a‖^2) / (1 + ‖D a‖^2)

@[simp] theorem lower_zero (A : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E) (D : E →L[ℝ] E) :
    lower A V D 0 = A 0 V V := by simp [lower]

theorem lower_smooth (hA : ContDiffAt ℝ ∞ A 0) (V : E) (D : E →L[ℝ] E) :
    ContDiffAt ℝ ∞ (lower A V D) 0 := by
  have h := (D.contDiff (n:=∞)).contDiffAt (x:=0)
  have hv := (contDiffAt_const (c:=V)).add h
  exact (((hA.clm_apply hv).clm_apply hv).sub (h.norm_sq ℝ)).div
    (contDiffAt_const.add (h.norm_sq ℝ)) (by simp)

theorem lower_le (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hv : ‖V‖ = 1) (hD : ∀ a, inner ℝ V (D a) = 0) (a : E) :
    ∃ Y : E, ‖Y‖ = 1 ∧ lower A V D a ≤ A a Y Y := by
  have hn : ‖V + D a‖^2 = 1 + ‖D a‖^2 := by rw [norm_add_sq_real,hv,hD]; ring
  have hp : 0 < ‖V + D a‖^2 := by rw [hn]; positivity
  have he : ‖V + D a‖ ≠ 0 := fun h => by rw [h] at hp; norm_num at hp
  refine ⟨‖V + D a‖⁻¹ • (V + D a),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ he]
  · simp only [lower,← hn,map_smul,smul_apply,smul_eq_mul]
    calc
      _ ≤ A a (V+D a) (V+D a) / ‖V+D a‖^2 :=
        div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hp.le
      _ = _ := by rw [div_eq_mul_inv,← inv_pow]; ring

theorem line_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f 0) (X : E) :
    ContDiffAt ℝ 2 (fun t : ℝ => f (t • X)) 0 := by
  have h : ContDiffAt ℝ 2 f ((0:ℝ) • X) := by rw [zero_smul]; exact hf.of_le (by simp)
  exact h.comp (f:=fun t : ℝ => t • X) 0 (contDiffAt_id.smul contDiffAt_const)

theorem entry_first (hA : ContDiffAt ℝ ∞ A 0) (X V W : E) :
    deriv (fun t : ℝ => A (t • X) V W) 0 = fderiv ℝ A 0 X V W := by
  have hd := (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_id' (0:ℝ)).smul_const X) (by simp)
  have h := (hd.clm_apply (hasDerivAt_const (0:ℝ) V)).clm_apply (hasDerivAt_const (0:ℝ) W)
  simpa only [Function.comp_apply,one_smul,map_zero,add_zero] using h.deriv

/-- Along a straight line in exponential coordinates, the two derivatives
depend only on the fixed-frame diagonal entry and the affine correction. -/
theorem lower_jets (hA : ContDiffAt ℝ ∞ A 0) (hs : ∀ a Y Z, A a Y Z = A a Z Y)
    (V : E) (D : E →L[ℝ] E) (X : E) :
    let f := fun t : ℝ => lower A V D (t • X)
    let h := fun t : ℝ => A (t • X) V V
    deriv f 0 = fderiv ℝ A 0 X V V + 2 * A 0 V (D X) ∧
    deriv (deriv f) 0 = deriv (deriv h) 0 + 4 * fderiv ℝ A 0 X V (D X) +
      2 * (A 0 (D X) (D X) - (1 + A 0 V V) * ‖D X‖^2) := by
  intro f h
  let g := fun t : ℝ => A (t • X) V (D X)
  let k := fun t : ℝ => A (t • X) (D X) (D X) - (1 + f t) * ‖D X‖^2
  let l := fun t : ℝ => 2 * g t + t * k t
  have he (t : ℝ) : f t = h t + t * l t := by
    have hn : ‖t • D X‖^2 = t^2 * ‖D X‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hp : 0 < 1 + t^2 * ‖D X‖^2 := by positivity
    simp only [f,h,l,g,k,lower,map_smul,hn,map_add,add_apply,
      smul_apply,smul_eq_mul,hs (t • X) (D X) V]
    field_simp
    ring
  have ha := line_smooth hA X
  have hf := line_smooth (lower_smooth hA V D) X
  have hb (Y Z : E) : ContDiffAt ℝ 2 (fun t : ℝ => A (t • X) Y Z) 0 :=
    (ha.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hk : ContDiffAt ℝ 2 k 0 := (hb (D X) (D X)).sub
    ((contDiffAt_const.add hf).mul contDiffAt_const)
  have hl : ContDiffAt ℝ 2 l 0 := (contDiffAt_const.mul (hb V (D X))).add (contDiffAt_id.mul hk)
  have hd := (((hb V (D X)).differentiableAt (by simp)).hasDerivAt.const_mul 2).add
    ((hasDerivAt_id' 0).mul (hk.differentiableAt (by simp)).hasDerivAt)
  obtain ⟨h1,h2⟩ := affine_jet (hb V V) hl he
  constructor
  · rw [h1,entry_first hA]
    simp [l,g]
  · have hl0 : deriv l 0 = 2 * deriv (fun t : ℝ => A (t • X) V (D X)) 0 + (1*k 0 + 0*deriv k 0) := hd.deriv
    rw [h2,hl0,entry_first hA]
    unfold h
    simp only [k,f,zero_smul,lower_zero,zero_mul]
    ring

end MAKH.AB.Largest
