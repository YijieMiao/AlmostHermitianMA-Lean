module

public import MAKH.ViscStrong
public import MAKH.ViscUpperTests

@[expose] public section

namespace MAKH.Strong

open Metric Filter Set Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For propagation of a maximum one only needs upper-contact tests by
negative exponentials, with arbitrarily small positive amplitudes. -/
def SmallBarriers (s : Set E) (u : E → ℝ) (l L B : ℝ) : Prop :=
  ∀ y : E, ∀ a : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ s,
    IsLocalMax (u + barrier ε a y) z → SubsolutionAt (-barrier ε a y) l L B z

variable [FiniteDimensional ℝ E] {s : Set E} {u : E → ℝ} {l L B : ℝ}

/-- If a closed ball lies in the domain and contains a maximum in its
interior, then its centre is also a maximum. -/
theorem usc_maximum_at_center (hs : IsOpen s) (hu : UpperSemicontinuousOn u s)
    (hl : 0 < l) (hop : SmallBarriers s u l L B)
    {p y : E} {R : ℝ} (hdom : closedBall y R ⊆ s) (hp : dist p y < R)
    (hmax : ∀ z ∈ s, u z ≤ u p) : u y = u p := by
  have hR : 0 < R := (dist_nonneg.trans_lt hp)
  have hy : y ∈ s := hdom (mem_closedBall_self hR.le)
  refine le_antisymm (hmax _ hy) (le_of_not_gt ?_)
  intro hlow
  let η := (u p - u y) / 2
  have hη : 0 < η := by unfold η; linarith
  have hc : UpperSemicontinuousAt u y := by
    intro b hb
    have h : ∀ᶠ z in 𝓝[s] y, u z < b := hu y hy b hb
    rwa [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hy)] at h
  have hnear : ∀ᶠ z in 𝓝 y, u z + η < u p := by
    filter_upwards [hc (u p - η) (by unfold η; linarith)] with z hz
    exact lt_sub_iff_add_lt.mp hz
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨a, ha⟩ := exists_gt (max 0 ((L + R*B) / (2 * (l*r^2))))
  obtain ⟨ha, hgap⟩ := max_lt_iff.mp ha
  have hgap' : L + R*B < 2*a*(l*r^2) := by
    linarith only [(div_lt_iff₀ (show 0 < 2 * (l*r^2) by positivity)).mp hgap]
  obtain ⟨ε,hsub,hε,hεη⟩ := ((hop y a).and
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < η from Ioo_mem_nhdsGT hη)).exists
  have hcbar : Continuous (barrier ε a y) :=
    continuous_iff_continuousAt.mpr fun z ↦ (barrier_smooth ε a y z).continuousAt
  have hcont : UpperSemicontinuousOn (u + barrier ε a y) (closedBall y R) :=
    (hu.mono hdom).add hcbar.continuousOn.upperSemicontinuousOn
  obtain ⟨z, hz, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨p, mem_closedBall.mpr hp.le⟩ (isCompact_closedBall y R) hcont
  have hpz : u p + barrier ε a y p ≤ u z + barrier ε a y z := hm (mem_closedBall.mpr hp.le)
  have hzp := hmax z (hdom hz)
  have hzr : r ≤ dist z y := by
    by_contra! h
    have hpos : 0 < barrier ε a y p := by unfold barrier; positivity
    have hbound : barrier ε a y z ≤ ε := by
      unfold barrier
      exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
    linarith only [hpos, hbound, hpz, hsmall h,hεη]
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
  have hq : ContDiffAt ℝ 2 (-barrier ε a y) z := (barrier_smooth ε a y z).neg
  apply barrier_exclusion hq (hsub z (hdom hz) hlcl)
    hl hε ha hr hzr hzR.le hgap'
  rw [neg_add_cancel]
  exact Eventually.of_forall fun _ ↦ le_rfl

/-- Local propagation. The coefficient bounds need only hold in this chart. -/
theorem usc_maximum_neighborhood (hs : IsOpen s) (hu : UpperSemicontinuousOn u s)
    (hl : 0 < l) (hop : SmallBarriers s u l L B)
    {p : E} (hp : p ∈ s) (hmax : ∀ z ∈ s, u z ≤ u p) :
    ∀ᶠ y in 𝓝 p, y ∈ s ∧ u y = u p := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs p hp
  filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy
  have hpy := mem_ball.mp hy
  refine ⟨hsub (mem_ball.mpr (hpy.trans (half_lt_self hr))), ?_⟩
  apply usc_maximum_at_center hs hu hl hop (R := r/2) _ (by rwa [dist_comm]) hmax
  intro z hz
  apply hsub
  rw [mem_ball]
  linarith only [dist_triangle z y p, mem_closedBall.mp hz, hpy]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]

/-- Strong maximum principle on a connected manifold. The subsolution
inequality and all coefficient bounds are required only on a neighbourhood
of each chart centre. No uniform choice over the atlas is needed. -/
theorem usc_maximum_manifold {f : M → ℝ} (hf : UpperSemicontinuous f)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      UpperSemicontinuousOn (localPotential E f p) s ∧ 0 < l ∧
      SmallBarriers s (localPotential E f p) l L B)
    {x : M} (hx : ∀ y, f y ≤ f x) :
    ∀ y, f y = f x := by
  let U := {y | f y = f x}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change f p = f x at hp
    obtain ⟨s, l, L, B, hs, hps, hsm, hl, hop⟩ := hc p
    have hcen : localPotential E f p (chartAt E p p) = f x := by
      rw [localPotential, Function.comp_apply, (chartAt E p).left_inv (mem_chart_source E p), hp]
    have hm : ∀ z ∈ s, localPotential E f p z ≤ localPotential E f p (chartAt E p p) :=
      fun z _ ↦ (hx ((chartAt E p).symm z)).trans_eq hcen.symm
    have hn := usc_maximum_neighborhood hs hsm hl hop hps hm
    have ht := ((chartAt E p).continuousAt (mem_chart_source E p)).tendsto
    filter_upwards [ht.eventually hn, (chartAt E p).open_source.mem_nhds (mem_chart_source E p)]
      with q hq hsrc
    have he := hq.2.trans hcen
    rwa [localPotential, Function.comp_apply, (chartAt E p).left_inv hsrc] at he
  have heq : U = f ⁻¹' Ici (f x) := by
    ext y
    exact ⟨fun h ↦ (show f y = f x from h).ge,fun h ↦ le_antisymm (hx y) h⟩
  have hcl : IsClopen U := ⟨heq.symm ▸ hf.isClosed_preimage (f x), ho⟩
  have hall := hcl.eq_univ ⟨x,rfl⟩
  exact fun y ↦ show y ∈ U from hall.symm ▸ mem_univ y

/-- The normalization step for an upper semicontinuous and a continuous potential. Upper tests for
the difference suffice, without pointwise differentiation of either function. -/
theorem usc_normalized_unique [CompactSpace M] [Nonempty M]
    {φ v : M → ℝ} (hφ : UpperSemicontinuous φ) (hv : Continuous v)
    (hnφ : sSup (range φ) = 0) (hnv : sSup (range v) = 0)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      UpperSemicontinuousOn (localPotential E (φ-v) p) s ∧ 0 < l ∧
      SmallBarriers s (localPotential E (φ-v) p) l L B) :
    φ = v := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  have hm : IsGreatest (range v) (v x) :=
    ⟨mem_range_self _, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  have hdiff : UpperSemicontinuous (φ-v) := by
    rw [sub_eq_add_neg]
    exact hφ.add hv.neg.upperSemicontinuous
  obtain ⟨p, _, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn univ_nonempty
    isCompact_univ (hdiff.upperSemicontinuousOn univ)
  have he : ∀ y, φ y - v y = φ p - v p :=
    usc_maximum_manifold hdiff hc (x := p) (fun y ↦ hp (mem_univ y))
  have hm' : IsGreatest (range φ) (φ x) := by
    refine ⟨mem_range_self _, ?_⟩
    rintro _ ⟨y,rfl⟩
    have hy : v y ≤ v x := hx (mem_univ y)
    linarith only [he x, he y, hy]
  funext y
  linarith only [he x, he y, hm.csSup_eq.symm.trans hnv, hm'.csSup_eq.symm.trans hnφ]

end MAKH.Strong


