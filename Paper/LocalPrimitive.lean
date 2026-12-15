module
public import Geometry.KahlerIdentification
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Radial homotopy for closed real two-forms in Section 7.4. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.LocalPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : E → E →L[ℝ] E →L[ℝ] ℝ} {p x : E} {R : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
def ray (p x : E) (t : ℝ) := p + t • (x-p)

def flux (β : E → E →L[ℝ] E →L[ℝ] ℝ) (p x : E) (t : ℝ) :=
  t • (β (ray p x t) (x-p))

def radial (β : E → E →L[ℝ] E →L[ℝ] ℝ) (p x : E) :=
  ∫ t in (0:ℝ)..1, flux β p x t

theorem ray_mem (hx : x ∈ ball p R) {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) :
    ray p x t ∈ ball p R := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_ball,dist_eq_norm,ray,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  rw [mem_ball,dist_eq_norm] at hx
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx

theorem flux_regular (hβ : ∀ y ∈ ball p R, ContDiffAt ℝ ∞ β y) :
    ContDiffOn ℝ ∞ (Function.uncurry (flux β p)) (ball p R ×ˢ uIcc (0:ℝ) 1) := by
  intro q hq
  have h : ContDiffAt ℝ ∞ (fun a : E × ℝ => ray p a.1 a.2) q := by
    unfold ray
    fun_prop
  exact (contDiffAt_snd.smul (((hβ _ (ray_mem hq.1 hq.2)).comp q h).clm_apply
    (contDiffAt_fst.sub contDiffAt_const))).contDiffWithinAt

theorem radial_regular (hβ : ∀ y ∈ ball p R, ContDiffAt ℝ ∞ β y) :
    ContDiffOn ℝ ∞ (radial β p) (ball p R) :=
  ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_ball (flux_regular hβ)

theorem dflux {t : ℝ} (hβ : DifferentiableAt ℝ β (ray p x t)) (X Y : E) :
    fderiv ℝ (fun z => flux β p z t) x X Y =
      t * (β (ray p x t) X Y + t * fderiv ℝ β (ray p x t) X (x-p) Y) := by
  have hs := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const p
  have hr := (hs.const_smul t).const_add p
  have hw := hβ.hasFDerivAt.comp x hr
  erw [((hw.clm_apply hs).const_smul t).fderiv]
  simp [ray];ring

theorem dflux_cont (hβ : ∀ y ∈ ball p R, ContDiffAt ℝ ∞ β y) (hx : x ∈ ball p R) :
    ContinuousOn (fun t => fderiv ℝ (fun z => flux β p z t) x) (uIcc (0:ℝ) 1) := by
  let F := Function.uncurry (flux β p)
  have hF (t) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ F (x,t) := by
    have h : ContDiffAt ℝ ∞ (fun a : E × ℝ => ray p a.1 a.2) (x,t) := by
      unfold ray
      fun_prop
    exact contDiffAt_snd.smul (((hβ _ (ray_mem hx ht)).comp (x,t) h).clm_apply
      (contDiffAt_fst.sub contDiffAt_const))
  have hc : ContinuousOn (fun t => fderiv ℝ F (x,t)) (uIcc (0:ℝ) 1) := by
    intro t ht
    exact (((hF t ht).fderiv_right (m:=0) (by simp)).continuousAt.comp
      (show ContinuousAt (fun s : ℝ => (x,s)) t by fun_prop)).continuousWithinAt
  refine (hc.clm_comp (continuousOn_const (c:=ContinuousLinearMap.inl ℝ E ℝ))).congr ?_
  intro t ht
  have ht' : HasFDerivAt (fun z : E => (z,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x)
  exact (((hF t ht).differentiableAt (by simp)).hasFDerivAt.comp x ht').fderiv


private theorem eval_cont {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {v : ℝ → A →L[ℝ] B}
    (h : ContinuousOn v (uIcc (0:ℝ) 1)) (a : A) :
    ContinuousOn (fun t => v t a) (uIcc (0:ℝ) 1) :=
  h.clm_apply continuousOn_const

theorem radial_primitive (hβ : ∀ y ∈ ball p R, ContDiffAt ℝ ∞ β y)
    (hs : ∀ y ∈ ball p R, ∀ X Y, β y X Y = -β y Y X)
    (hc : ∀ y ∈ ball p R, ∀ X Y Z, fderiv ℝ β y X Y Z -
        fderiv ℝ β y Y X Z + fderiv ℝ β y Z X Y = 0)
    (hx : x ∈ ball p R) (X Y : E) :
    fderiv ℝ (radial β p) x X Y - fderiv ℝ (radial β p) x Y X = β x X Y := by
  let A := fun t => fderiv ℝ (fun z => flux β p z t) x
  have ha : ContinuousOn A (uIcc (0:ℝ) 1) := dflux_cont hβ hx
  have hi := ContinuousOn.intervalIntegrable (u:=A) (μ:=volume) ha
  have ha' (V W : E) := (eval_cont (eval_cont ha V) W).intervalIntegrable (μ:=volume)
  have hh (V W : E) : fderiv ℝ (radial β p) x V W =
      ∫ t in (0:ℝ)..1, A t V W := by
    have hr := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume)
      (isOpen_ball.mem_nhds hx) ((flux_regular hβ).of_le (by simp))
    unfold radial
    rw [hr.fderiv,ContinuousLinearMap.intervalIntegral_apply hi,
      ContinuousLinearMap.intervalIntegral_apply (ContinuousOn.intervalIntegrable (u:=fun t => A t V) (eval_cont ha V))]
  let G := fun t : ℝ => t^2 * β (ray p x t) X Y
  have hG (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt G (A t X Y - A t Y X) t := by
    have hz := ray_mem hx ht
    have hd := (hβ _ hz).differentiableAt (by simp)
    have h₀ : HasDerivAt (ray p x) (x-p) t := by
      unfold ray
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-p)).const_add p
    have hh' := (hd.hasFDerivAt.comp_hasDerivAt t h₀).clm_apply (hasDerivAt_const t X)
    have hi' := ((hasDerivAt_id' t).pow 2).mul (hh'.clm_apply (hasDerivAt_const t Y))
    convert hi' using 1
    · rfl
    dsimp [A]
    rw [dflux hd,dflux hd,hs _ hz Y X]
    have he := hc _ hz (x-p) X Y
    simp only [pow_one,mul_one,map_zero,add_zero]
    linear_combination -(t^2) * he
  rw [hh,hh,← intervalIntegral.integral_sub (ha' X Y) (ha' Y X),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG ((ha' X Y).sub (ha' Y X))]
  simp [G,ray]

end MAKH.LocalPotential
