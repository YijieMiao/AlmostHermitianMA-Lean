module

public import MAKH.Projection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Strong maximum principle for real elliptic operators in charts

At a strict drop from a maximum, add a small radial exponential centred at
the lower point. The maximum of the sum lies off the outer sphere by strict
radial decrease. Continuity excludes a whole ball at the centre, with radius
independent of the exponential rate. A sufficiently large rate then contradicts
the second derivative test throughout the remaining annulus. No assumption
on boundary regularity or coefficient derivatives is used.
-/

namespace MAKH.Strong

open Metric Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-- A quadratic form written as a continuous bilinear map. -/
abbrev Tensor (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F →L[ℝ] F →L[ℝ] ℝ

/-- Euclidean metric, viewed as a real bilinear form. -/
noncomputable def metricTensor : Tensor E := innerSL ℝ

/-- The real rank-one form (w,z) ↦ ⟪v,w⟫ ⟪v,z⟫. -/
noncomputable def radial (v : E) : Tensor E :=
  (innerSL ℝ v).smulRight (innerSL ℝ v)

/-- Radial barrier with variable amplitude and concentration. -/
noncomputable def barrier (ε a : ℝ) (y z : E) : ℝ :=
  ε * Real.exp (-a * ‖z - y‖ ^ 2)

theorem barrier_smooth (ε a : ℝ) (y z : E) :
    ContDiffAt ℝ 2 (barrier ε a y) z := by
  unfold barrier
  exact contDiffAt_const.mul (contDiffAt_const.mul
    (ContDiffAt.norm_sq ℝ (contDiffAt_id.sub contDiffAt_const))).exp

theorem barrier_gradient (ε a : ℝ) (y z : E) :
    HasFDerivAt (barrier ε a y) ((-2 * a * barrier ε a y z) • innerSL ℝ (z-y)) z := by
  have h := (((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).norm_sq).const_mul (-a)).exp).const_mul ε
  convert! h using 1
  ext v
  simp [barrier]
  ring

theorem barrier_hessian (ε a : ℝ) (y z : E) :
    HasFDerivAt (fderiv ℝ (barrier ε a y))
      ((2 * a * barrier ε a y z) • ((2*a) • radial (z-y) - (metricTensor (E := E)))) z := by
  have he : fderiv ℝ (barrier ε a y) =
      fun x ↦ (-2 * a * barrier ε a y x) • innerSL ℝ (x-y) :=
    funext fun x ↦ (barrier_gradient ε a y x).fderiv
  rw [he]
  have hd := (metricTensor (E := E)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)
  have h := ((barrier_gradient ε a y z).const_mul (-2*a)).fun_smul hd
  convert! h using 1
  ext v w
  simp [radial, metricTensor]
  ring!

/-- Pointwise uniformly elliptic inequality with trace bound and bounded drift.
The principal part acts on ordinary real Hessians. The coefficients can be
chosen separately at every point, with no measurability requirement. -/
def SubsolutionAt (u : E → ℝ) (l L B : ℝ) (z : E) : Prop :=
  ∃ (A : Tensor E →ₗ[ℝ] ℝ) (b : E),
    (∀ H : Tensor E, (∀ v, H v v ≤ 0) → A H ≤ 0) ∧
    (∀ v : E, l * ‖v‖ ^ 2 ≤ A (radial v)) ∧ A metricTensor ≤ L ∧ ‖b‖ ≤ B ∧
    0 ≤ A (fderiv ℝ (fderiv ℝ u) z) + fderiv ℝ u z b

/-- No interior maximum of the perturbed subsolution in the indicated annulus. -/
theorem barrier_exclusion {u : E → ℝ} {l L B ε a r R : ℝ} {y z : E}
    (hu : ContDiffAt ℝ 2 u z) (hop : SubsolutionAt u l L B z)
    (hl : 0 < l) (hε : 0 < ε) (ha : 0 < a) (hr : 0 < r)
    (hsmall : r ≤ ‖z-y‖) (hlarge : ‖z-y‖ ≤ R)
    (hgap : L + R*B < 2*a*(l*r^2)) :
    ¬IsLocalMax (u + barrier ε a y) z := by
  intro hmax
  obtain ⟨A, b, hmono, hell, htr, hb, hop⟩ := hop
  have hd := barrier_gradient ε a y
  have hdd := barrier_hessian ε a y z
  have hgrad := hmax.fderiv_eq_zero
  rw [fderiv_add (hu.differentiableAt (by simp)) (hd z).differentiableAt, (hd z).fderiv] at hgrad
  have hbgrad := DFunLike.congr_fun hgrad b
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, zero_apply] at hbgrad
  have he : fderiv ℝ (u + barrier ε a y) =ᶠ[𝓝 z]
      fderiv ℝ u + fderiv ℝ (barrier ε a y) := by
    filter_upwards [hu.eventually (by simp)] with x hx
    exact fderiv_add (hx.differentiableAt (by simp)) (hd x).differentiableAt
  have hneg := hmono (fderiv ℝ (fderiv ℝ (u + barrier ε a y)) z) fun v ↦ by
    simpa [Chart.realHessian] using
      Chart.realHessian_nonpos (u := u + barrier ε a y) 0 (hu.add (barrier_smooth ε a y z)) hmax v
  erw [he.fderiv_eq, fderiv_add (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
      hdd.differentiableAt, hdd.fderiv, map_add, map_smul, map_sub A ((2*a) • radial (z-y)) metricTensor, map_smul,
      smul_eq_mul, smul_eq_mul] at hneg
  have hnorm := ((le_abs_self _).trans (abs_real_inner_le_norm (z-y) b)).trans
    (mul_le_mul hlarge hb (norm_nonneg _) ((norm_nonneg _).trans hlarge))
  have hrank := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le hsmall 2) hl.le).trans (hell (z-y))
  have hpos : 0 < 2*a*A (radial (z-y)) - A metricTensor - ⟪z-y,b⟫ := by
    linarith only [hnorm, htr, hgap, mul_le_mul_of_nonneg_left hrank (show 0 ≤ 2*a by positivity)]
  have hc : 0 < 2*a*barrier ε a y z := by unfold barrier; positivity
  linarith only [mul_pos hc hpos, hneg, hbgrad, hop]

variable [FiniteDimensional ℝ E] {s : Set E} {u : E → ℝ} {l L B : ℝ}

/-- If a closed ball lies in the domain and contains a maximum in its
interior, then its centre is also a maximum. -/
theorem maximum_at_center (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s)
    (hl : 0 < l) (hop : ∀ z ∈ s, SubsolutionAt u l L B z)
    {p y : E} {R : ℝ} (hdom : closedBall y R ⊆ s) (hp : dist p y < R)
    (hmax : ∀ z ∈ s, u z ≤ u p) : u y = u p := by
  have hR : 0 < R := (dist_nonneg.trans_lt hp)
  have hy : y ∈ s := hdom (mem_closedBall_self hR.le)
  refine le_antisymm (hmax _ hy) (le_of_not_gt ?_)
  intro hlow
  let ε := (u p - u y) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hc := (hu.contDiffAt (hs.mem_nhds hy)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 y, u z + ε < u p :=
    (hc.add continuousAt_const).eventually_lt continuousAt_const
      (show u y + ε < u p by unfold ε; linarith)
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨a, ha⟩ := exists_gt (max 0 ((L + R*B) / (2 * (l*r^2))))
  obtain ⟨ha, hgap⟩ := max_lt_iff.mp ha
  have hgap' : L + R*B < 2*a*(l*r^2) := by
    linarith only [(div_lt_iff₀ (show 0 < 2 * (l*r^2) by positivity)).mp hgap]
  have hcbar : Continuous (barrier ε a y) :=
    continuous_iff_continuousAt.mpr fun z ↦ (barrier_smooth ε a y z).continuousAt
  have hcont : ContinuousOn (u + barrier ε a y) (closedBall y R) :=
    (hu.continuousOn.mono hdom).add hcbar.continuousOn
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall y R).exists_isMaxOn
    ⟨p, mem_closedBall.mpr hp.le⟩ hcont
  have hpz : u p + barrier ε a y p ≤ u z + barrier ε a y z := hm (mem_closedBall.mpr hp.le)
  have hzp := hmax z (hdom hz)
  have hzr : r ≤ dist z y := by
    by_contra! h
    have hpos : 0 < barrier ε a y p := by unfold barrier; positivity
    have hbound : barrier ε a y z ≤ ε := by
      unfold barrier
      exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
    linarith only [hpos, hbound, hpz, hsmall h]
  have hzR : dist z y < R := by
    by_contra! h
    have hlt := hp.trans_le h
    rw [dist_eq_norm, dist_eq_norm] at hlt
    have hlt' : barrier ε a y z < barrier ε a y p :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0))
          (neg_lt_zero.mpr ha))) hε
    linarith only [hlt', hpz, hzp]
  have hlcl : IsLocalMax (u + barrier ε a y) z := hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hzR)) ball_subset_closedBall)
  rw [dist_eq_norm] at hzr hzR
  exact barrier_exclusion (hu.contDiffAt (hs.mem_nhds (hdom hz))) (hop z (hdom hz))
    hl hε ha hr hzr hzR.le hgap' hlcl

/-- Local propagation. The coefficient bounds need only hold in this chart. -/
theorem maximum_neighborhood (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s)
    (hl : 0 < l) (hop : ∀ z ∈ s, SubsolutionAt u l L B z)
    {p : E} (hp : p ∈ s) (hmax : ∀ z ∈ s, u z ≤ u p) :
    ∀ᶠ y in 𝓝 p, y ∈ s ∧ u y = u p := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs p hp
  filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy
  have hpy := mem_ball.mp hy
  refine ⟨hsub (mem_ball.mpr (hpy.trans (half_lt_self hr))), ?_⟩
  apply maximum_at_center hs hu hl hop (R := r/2) _ (by rwa [dist_comm]) hmax
  intro z hz
  apply hsub
  rw [mem_ball]
  linarith only [dist_triangle z y p, mem_closedBall.mp hz, hpy]

/-- Strong maximum principle on an arbitrary connected open set. -/
theorem strong_maximum (hs : IsOpen s) (hc : IsPreconnected s)
    (hu : ContDiffOn ℝ 2 u s) (hl : 0 < l) (hop : ∀ z ∈ s, SubsolutionAt u l L B z)
    {x : E} (hx : x ∈ s) (hmax : ∀ z ∈ s, u z ≤ u x) :
    ∀ y ∈ s, u y = u x := by
  let U := {p | p ∈ s ∧ u p = u x}
  let V := {p | p ∈ s ∧ u p < u x}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hmp : ∀ z ∈ s, u z ≤ u p := fun z hz ↦ (hmax z hz).trans_eq hp.2.symm
    filter_upwards [maximum_neighborhood hs hu hl hop hp.1 hmp] with y hy
    exact ⟨hy.1, hy.2.trans hp.2⟩
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hcu := (hu.contDiffAt (hs.mem_nhds hp.1)).continuousAt
    filter_upwards [hs.mem_nhds hp.1, hcu.eventually_lt continuousAt_const hp.2]
      with y hy hy'
    exact ⟨hy, hy'⟩
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ hp hq ↦ hq.2.ne hp.2
  have hsub : s ⊆ U ∪ V := by
    intro p hp
    rcases (hmax p hp).eq_or_lt with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hxs : (s ∩ U).Nonempty := ⟨x, hx, hx, rfl⟩
  exact fun _ hy ↦ (hc.subset_left_of_subset_union hU hV hd hsub hxs hy).2

end MAKH.Strong
