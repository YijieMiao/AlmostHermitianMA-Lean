module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import MAKH.BTLineLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped ContDiff
namespace MAKH.LocalPotential

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 85000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! A local right inverse to a single Cauchy–Riemann operator. The integral
has no singular factor in polar coordinates. Its angular derivative term
integrates to zero before passing to the radial integral. -/

private theorem smoothInt {f : E → ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..R, f x t) := by
  simp_rw [intervalIntegral.integral_of_le hR]
  exact ContDiff.parametric_integral (f := f) (n := ⊤) isCompact_Icc
    Ioc_subset_Icc_self (measure_Ioc_lt_top.ne) hf

private theorem dirInt {f : E → ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f.uncurry) (x v : E) :
    fderiv ℝ (fun y => ∫ t in (0:ℝ)..R, f y t) x v =
      ∫ t in (0:ℝ)..R, fderiv ℝ (fun y => f y t) x v := by
  have hp : Continuous (fun t => fderiv ℝ (fun y => f y t) x) := by
    have h : ContDiffOn ℝ (0+1) f.uncurry (univ ×ˢ (univ : Set ℝ)) :=
      (hf.of_le (by simp)).contDiffOn
    have h' := (h.fderiv_left (n := 0) isOpen_univ).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at h'
    exact h'.comp (continuous_const.prodMk continuous_id)
  rw [← ContinuousLinearMap.intervalIntegral_apply (hp.intervalIntegrable _ _) v]
  simp_rw [intervalIntegral.integral_of_le hR]
  rw [(hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := f) (x₀ := x) univ_mem
    isCompact_Icc (measure_Ioc_lt_top.ne) Ioc_subset_Icc_self
    ((hf.of_le (by simp)).contDiffOn)).fderiv]

private def spin (v w : E) (t : ℝ) : E := Real.cos t • v + Real.sin t • w
private def phase (t : ℝ) : ℂ := Complex.ofRealCLM (Real.cos t) - Complex.I * Complex.ofRealCLM (Real.sin t)
private def orbit (x v w : E) (r t : ℝ) := x + r • spin v w t
private def term (f : E → ℂ) (v w : E) (r : ℝ) (x : E) (t : ℝ) :=
  phase t * f (orbit x v w r t)
private def turn : ℝ := 2 * Real.pi
private theorem turn_pos : 0 < turn := by unfold turn; positivity

private def layer (f : E → ℂ) (v w : E) (x : E) (r : ℝ) :=
  ∫ t in (0:ℝ)..turn, term f v w r x t
private def disc (f : E → ℂ) (v w : E) (R : ℝ) (x : E) :=
  ∫ r in (0:ℝ)..R, layer f v w x r

variable {f : E → ℂ}

private theorem smoothLayer (hf : ContDiff ℝ ∞ f) (v w : E) :
    ContDiff ℝ ∞ (layer f v w).uncurry := by
  apply smoothInt (f := fun a : E × ℝ => term f v w a.2 a.1) turn_pos.le
  unfold Function.uncurry term orbit phase spin
  fun_prop

private theorem smoothDisc (hf : ContDiff ℝ ∞ f) (v w : E) {R : ℝ} (hR : 0 ≤ R) :
    ContDiff ℝ ∞ (disc f v w R) :=
  smoothInt hR (smoothLayer hf v w)

private theorem dirLayer (hf : ContDiff ℝ ∞ f) (v w x u : E) (r : ℝ) :
    fderiv ℝ (fun y => layer f v w y r) x u =
      layer (fun y => fderiv ℝ f y u) v w x r := by
  have hs : ContDiff ℝ ∞ (term f v w r).uncurry := by
    unfold Function.uncurry term orbit phase spin
    fun_prop
  unfold layer
  rw [dirInt turn_pos.le hs]
  apply intervalIntegral.integral_congr
  intro t _
  have ho := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (r • spin v w t)
  have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp x ho).const_mul (phase t)
  simp only [term, orbit, Function.comp_def, id_eq] at h ⊢
  rw [h.fderiv]
  simp

private def CR (f : E → ℂ) (u z : E) (x : E) :=
  fderiv ℝ f x u + Complex.I * fderiv ℝ f x z

private theorem dirDisc (hf : ContDiff ℝ ∞ f) (v w x u : E) {R : ℝ} (hR : 0 ≤ R) :
    fderiv ℝ (disc f v w R) x u =
      disc (fun y => fderiv ℝ f y u) v w R x := by
  unfold disc
  rw [dirInt hR (smoothLayer hf v w)]
  exact intervalIntegral.integral_congr fun r _ => dirLayer hf v w x u r

private theorem addDisc {g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v w x : E) (R : ℝ) (c : ℂ) :
    disc (fun y => f y + c * g y) v w R x =
      disc f v w R x + c * disc g v w R x := by
  have hl {a : E → ℂ} (ha : ContDiff ℝ ∞ a) :
      Continuous (fun r => layer a v w x r) :=
    (smoothLayer ha v w).continuous.comp (continuous_const.prodMk continuous_id)
  unfold disc
  erw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hl hf).intervalIntegrable _ _)
      (((continuous_const (y := c)).mul (hl hg)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have ht {a : E → ℂ} (ha : ContDiff ℝ ∞ a) :
      Continuous (term a v w r x) := by
    have h := ha.continuous
    unfold term phase orbit spin
    fun_prop
  simp only [Pi.mul_apply]
  unfold layer
  erw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ht hf).intervalIntegrable _ _)
      (((continuous_const (y := c)).mul (ht hg)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Pi.mul_apply,term]
  ring

private theorem smoothDir (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem crDisc (hf : ContDiff ℝ ∞ f) (v w x u z : E) {R : ℝ} (hR : 0 ≤ R) :
    CR (disc f v w R) u z x = disc (CR f u z) v w R x := by
  unfold CR
  rw [dirDisc hf v w x u hR, dirDisc hf v w x z hR,
      addDisc (smoothDir hf u) (smoothDir hf z)]

private theorem tangent (hf : ContDiff ℝ ∞ f) (x v w : E) (r t : ℝ) :
    HasDerivAt (fun s => f (orbit x v w r s))
      (fderiv ℝ f (orbit x v w r t) (r • (-Real.sin t • v + Real.cos t • w))) t := by
  have hp := ((Real.hasDerivAt_cos t).smul_const v).add ((Real.hasDerivAt_sin t).smul_const w)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hp.const_smul r).const_add x))

private theorem tangent_zero (hf : ContDiff ℝ ∞ f) (x v w : E) (r : ℝ) :
    (∫ t in (0:ℝ)..turn,
      fderiv ℝ f (orbit x v w r t) (r • (-Real.sin t • v + Real.cos t • w))) = 0 := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tangent hf x v w r t) (Continuous.intervalIntegrable (by
      unfold orbit spin
      fun_prop) _ _)]
  simp [turn,orbit,spin]

private theorem polar (v w : E) (A : E →L[ℝ] ℂ) (r t : ℝ) (hr : 0 < r) :
    phase t * (A v + Complex.I * A w) = A (spin v w t) +
      (Complex.I / (r : ℂ)) * A (r • (-Real.sin t • v + Real.cos t • w)) := by
  simp only [spin,phase,map_add,map_smul,Complex.real_smul,Complex.ofRealCLM_apply,Complex.ofReal_neg]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

private def circles (f : E → ℂ) (x v w : E) (r : ℝ) :=
  ∫ t in (0:ℝ)..turn, f (orbit x v w r t)

private theorem rad_deriv (hf : ContDiff ℝ ∞ f) (x v w : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (circles f x v w) (layer (CR f v w) v w x r) r := by
  let F := fun (a t : ℝ) => f (orbit x v w a t)
  have hF : ContDiff ℝ ∞ F.uncurry := by
    unfold F Function.uncurry orbit spin
    fun_prop
  have hm : ContDiff ℝ ∞ (circles f x v w) := smoothInt turn_pos.le hF
  have hh := (hm.differentiable (by simp) r).hasFDerivAt.hasDerivAt
  convert hh using 1
  change _ = fderiv ℝ (fun a => ∫ t in (0:ℝ)..turn, F a t) r 1
  rw [dirInt turn_pos.le hF]
  let A := fun t => fderiv ℝ f (orbit x v w r t)
  have hA : Continuous A := by
    have h := hf.continuous_fderiv (by simp)
    unfold A orbit spin
    fun_prop
  have hp (t : ℝ) : fderiv ℝ (fun y => F y t) r 1 = A t (spin v w t) := by
    have he : HasDerivAt (fun s => orbit x v w s t) (spin v w t) r := by
      simpa only [one_smul, orbit] using (((hasDerivAt_id' r).smul_const (spin v w t)).const_add x)
    have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r he
    exact h.hasFDerivAt.fderiv.symm ▸ by simp [A]
  simp_rw [hp]
  unfold layer term CR
  simp_rw [fun t => polar v w (fderiv ℝ f (orbit x v w r t)) r t hr]
  have ha : Continuous (fun t => A t (spin v w t)) := by unfold spin; fun_prop
  have hb : Continuous (fun t => Complex.I / (r : ℂ) *
      A t (r • (-Real.sin t • v + Real.cos t • w))) := by fun_prop
  erw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, tangent_zero hf x v w r, mul_zero, add_zero]

private theorem cr_disc_eq (hf : ContDiff ℝ ∞ f) (x v w : E) {R : ℝ} (hR : 0 < R)
    (hb : ∀ t, f (orbit x v w R t) = 0) :
    CR (disc f v w R) v w x = -(turn : ℂ) * f x := by
  have hc : ContDiff ℝ ∞ (CR f v w) :=
    (smoothDir hf v).add (contDiff_const.mul (smoothDir hf w))
  have hi : Continuous (fun r => layer (CR f v w) v w x r) :=
    (smoothLayer hc v w).continuous.comp (continuous_const.prodMk continuous_id)
  have hm : ContDiff ℝ ∞ (circles f x v w) := by
    apply smoothInt (f := fun a t => f (orbit x v w a t)) turn_pos.le
    unfold Function.uncurry orbit spin
    fun_prop
  rw [crDisc hf v w x v w hR.le]
  unfold disc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hm.continuous.continuousOn
    (fun _ h => rad_deriv hf x v w h.1) (hi.intervalIntegrable _ _)]
  unfold circles
  simp_rw [hb]
  simp [orbit,Complex.real_smul]

private theorem no_term {u z x v w : E} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 < R)
    (hg : ∀ r ∈ Icc (0:ℝ) R, ∀ t, CR f u z (orbit x v w r t) = 0) :
    CR (disc f v w R) u z x = 0 := by
  rw [crDisc hf v w x u z hR.le]
  have hh (r) (hr : r ∈ uIcc (0:ℝ) R) : layer (CR f u z) v w x r = 0 := by
    rw [uIcc_of_le hR.le] at hr
    simp [layer, term, hg r hr]
  unfold disc
  rw [intervalIntegral.integral_congr hh]
  simp

private theorem spin_norm (v w : E) (t : ℝ) :
    ‖spin v w t‖ ≤ ‖v‖ + ‖w‖ := by
  unfold spin
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

private theorem spin_proj (v w : E) (ℓ : E →L[ℝ] ℂ) (hl : ℓ v = 1)
    (hw : ℓ w = Complex.I) (t : ℝ) : ‖ℓ (spin v w t)‖ = 1 := by
  simpa only [spin,map_add,map_smul,hl,hw,Complex.real_smul,mul_one,
    Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_cos_add_sin_mul_I t

private theorem const_cr (hf : ContDiff ℝ ∞ f) (a : ℂ) (u z x : E) :
    CR (fun y => a * f y) u z x = a * CR f u z x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt).const_mul a
  simp [CR,h.fderiv]
  ring

private theorem transverse {ℓ : E →L[ℝ] ℂ} {h : ℂ → ℂ}
    (hh : ContDiff ℝ ∞ h) (a : ℂ) (p u z : E)
    (hu : ℓ u = 0) (hz : ℓ z = 0) (hg : DifferentiableAt ℝ f p)
    (he : CR f u z p = 0) :
    CR (fun y => h (ℓ y - a) * f y) u z p = 0 := by
  have hh' := ((hh.differentiable (by simp) _).hasFDerivAt.comp p
    ((ℓ.hasFDerivAt).sub_const a)).mul hg.hasFDerivAt
  simp only [Function.comp_def] at hh'
  unfold CR at *
  erw [hh'.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply,hu,hz,map_zero,smul_eq_mul]
  linear_combination h (ℓ p - a) * he

private theorem localize {p : E} (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    [HasContDiffBump E] :
    ∃ f₀ : E → ℂ, ContDiff ℝ ∞ f₀ ∧ f₀ =ᶠ[𝓝 p] f := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  let η : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => η x • f x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hx : x ∈ closedBall p r
    · exact η.contDiff.contDiffAt.smul (hh hx)
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have h := η.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hy)).le
      simp [h]
  · filter_upwards [closedBall_mem_nhds p (half_pos hr)] with y hy
    rw [η.one_of_mem_closedBall hy,one_smul]

/-- A single component of the inhomogeneous Cauchy–Riemann equation.
The cutoff in the distinguished coordinate is constant in every
previously treated complex direction. -/
theorem solve_direction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (j : V →L[ℝ] V) (v p : V) (g : V → ℂ)
    (ℓ : V →L[ℝ] ℂ) (hl : ℓ v = 1) (hj : ∀ w, ℓ (j w) = Complex.I * ℓ w)
    (W : Fin n → V) (s : Finset (Fin n)) (hs : ∀ i ∈ s, ℓ (W i) = 0)
    (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x ∧ ∀ i ∈ s,
      fderiv ℝ g x (W i) + Complex.I * fderiv ℝ g x (j (W i)) = 0) :
    ∃ u : V → ℂ, ContDiff ℝ ∞ u ∧ ∀ᶠ x in 𝓝 p,
      fderiv ℝ u x v + Complex.I * fderiv ℝ u x (j v) = g x ∧
      ∀ i ∈ s, fderiv ℝ u x (W i) + Complex.I * fderiv ℝ u x (j (W i)) = 0 := by
  obtain ⟨f₀,hf₀,he⟩ := localize (f := g) (hg.mono fun _ h => h.1)
  have he' : ∀ᶠ x in 𝓝 p, ∀ i ∈ s, CR f₀ (W i) (j (W i)) x = 0 := by
    filter_upwards [he.eventuallyEq_nhds, hg] with x hx hx' i hi
    unfold CR
    rw [hx.fderiv_eq]
    exact hx'.2 i hi
  obtain ⟨δ,hδ,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he'
  let L := ‖v‖ + ‖j v‖ + 1
  have hL : 0 < L := by unfold L; positivity
  let R := (δ/2)/L
  have hR : 0 < R := by unfold R; positivity
  let η : ContDiffBump (0:ℂ) := ⟨R/4,R/2,by positivity,by linarith⟩
  let h := fun a => Complex.ofRealCLM (η a)
  have hh : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp η.contDiff
  let f := fun y => h (ℓ y - ℓ p) * f₀ y
  have hf : ContDiff ℝ ∞ f := hh.comp (ℓ.contDiff.sub contDiff_const) |>.mul hf₀
  let c : ℂ := (-(turn : ℂ))⁻¹
  have hdiff := smoothDisc hf v (j v) hR.le
  refine ⟨fun y => c * disc f v (j v) R y,contDiff_const.mul hdiff,?_⟩
  have hn : ∀ᶠ x in 𝓝 p, ‖ℓ x - ℓ p‖ < R/4 :=
    (isOpen_lt (ℓ.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simp; positivity)
  filter_upwards [hn, ball_mem_nhds p (half_pos hδ),he] with x hx hx' hx₀
  constructor
  · have hb (t) : f (orbit x v (j v) R t) = 0 := by
      have ht := spin_proj v (j v) ℓ hl (by rw [hj,hl,mul_one]) t
      have heq : ℓ (orbit x v (j v) R t) - ℓ p =
          R • ℓ (spin v (j v) t) + (ℓ x - ℓ p) := by
        rw [orbit,map_add,map_smul]; abel
      have ha := norm_sub_le (ℓ (orbit x v (j v) R t) - ℓ p) (ℓ x - ℓ p)
      rw [heq,add_sub_cancel_right,norm_smul,ht,Real.norm_eq_abs,abs_of_pos hR] at ha
      have hz := η.zero_of_le_dist (x := ℓ (orbit x v (j v) R t) - ℓ p) (by
        rw [dist_zero_right,heq]
        change R/2 ≤ _
        linarith)
      simp [f,h,hz]
    have h0 : f x = g x := by
      have h1 := η.one_of_mem_closedBall (x := ℓ x - ℓ p) (by
        rw [mem_closedBall,dist_zero_right];exact hx.le)
      simp [f,h,h1,hx₀]
    change CR _ v (j v) x = _
    rw [const_cr hdiff,cr_disc_eq hf x v (j v) hR hb,h0,← mul_assoc]
    have ht : (turn : ℂ) ≠ 0 := by exact_mod_cast turn_pos.ne'
    rw [show c * -(turn : ℂ) = 1 from inv_mul_cancel₀ (neg_ne_zero.mpr ht),one_mul]
  · intro i hi
    change CR _ (W i) (j (W i)) x = 0
    rw [const_cr hdiff]
    suffices CR (disc f v (j v) R) (W i) (j (W i)) x = 0 by rw [this,mul_zero]
    apply no_term hf hR
    intro r hr t
    have hq : orbit x v (j v) r t ∈ closedBall p δ := by
      have hd : dist (orbit x v (j v) r t) x ≤ δ/2 := by
        rw [orbit,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
        refine (mul_le_mul hr.2 ((spin_norm v (j v) t).trans
          (show ‖v‖ + ‖j v‖ ≤ L by unfold L;linarith)) (norm_nonneg _) hR.le).trans ?_
        unfold R
        rw [div_mul_cancel₀ _ hL.ne']
      rw [mem_closedBall]
      exact (dist_triangle _ x _).trans (by linarith [mem_ball.mp hx'])
    exact transverse (ℓ := ℓ) hh (ℓ p) _ _ _ (hs i hi)
      (by rw [hj,hs i hi,mul_zero]) (hf₀.differentiable (by simp) _) (hsmall hq i hi)

end MAKH.LocalPotential
