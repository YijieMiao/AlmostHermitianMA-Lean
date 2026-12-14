module

public import MAKH.StrongChart

@[expose] public section

/-!
# Upper tests and propagation of a maximum

For the viscosity comparison in MA §4 we only require continuity of the
difference. Every upper test is allowed its own coefficients, subject to
the same local bounds. Only a negative exponential is needed as a test
in the proof, and no derivative is taken of the continuous difference.
-/

namespace MAKH.Strong

open Metric Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A viscosity subsolution test. The additive constant in a touching
test plays no role in a differential inequality without a zero-order term. -/
def UpperAt (u : E → ℝ) (l L B : ℝ) (z : E) : Prop :=
  ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → IsLocalMax (u-q) z → SubsolutionAt q l L B z

/-- At a contact, the negative barrier itself is the upper test. -/
theorem visc_barrier_exclusion {u : E → ℝ} {l L B ε a r R : ℝ} {y z : E}
    (hop : UpperAt u l L B z)
    (hl : 0 < l) (hε : 0 < ε) (ha : 0 < a) (hr : 0 < r)
    (hsmall : r ≤ ‖z-y‖) (hlarge : ‖z-y‖ ≤ R)
    (hgap : L + R*B < 2*a*(l*r^2)) :
    ¬IsLocalMax (u + barrier ε a y) z := by
  intro hmax
  have hq : ContDiffAt ℝ 2 (-barrier ε a y) z := (barrier_smooth ε a y z).neg
  have htest := hop (-barrier ε a y) hq (by rw [sub_neg_eq_add]; exact hmax)
  apply barrier_exclusion hq htest hl hε ha hr hsmall hlarge hgap
  rw [neg_add_cancel]
  exact Eventually.of_forall fun _ ↦ le_rfl

/-- Classical and upper-test inequalities agree at every C² point.
For the forward implication one may take the function itself as test.
For the reverse implication monotonicity transfers the Hessian bound. -/
theorem upperAt_iff_of_contDiffAt {u : E → ℝ} {l L B : ℝ} {z : E}
    (hu : ContDiffAt ℝ 2 u z) : UpperAt u l L B z ↔ SubsolutionAt u l L B z := by
  constructor
  · intro h
    apply h u hu
    rw [sub_self]
    exact Eventually.of_forall fun _ ↦ le_rfl
  · rintro ⟨A,b,hm,he,ht,hb,hop⟩ q hq hmax
    refine ⟨A,b,hm,he,ht,hb,?_⟩
    have hd := hmax.fderiv_eq_zero
    rw [fderiv_sub (hu.differentiableAt (by simp)) (hq.differentiableAt (by simp)),
      sub_eq_zero] at hd
    have hdiff : fderiv ℝ (u-q) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ q := by
      filter_upwards [hu.eventually (by simp), hq.eventually (by simp)] with x hx hy
      exact fderiv_sub (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    have hneg := hm (fderiv ℝ (fderiv ℝ (u-q)) z) fun v ↦ by
      simpa [Chart.realHessian] using
        Chart.realHessian_nonpos (u := u-q) 0 (hu.sub hq) hmax v
    erw [hdiff.fderiv_eq, fderiv_sub (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
      (hq.fderiv_right (m := 1) le_rfl).differentiableAt_one,
      map_sub A (fderiv ℝ (fderiv ℝ u) z) (fderiv ℝ (fderiv ℝ q) z)] at hneg
    rw [hd] at hop
    exact hop.trans (add_le_add (sub_nonpos.mp hneg) le_rfl)

/-- Equivalence with literal touching from above. Translating a test to
make its value agree with u changes neither derivative. -/
theorem upperAt_iff_touch {u : E → ℝ} {l L B : ℝ} {z : E} :
    UpperAt u l L B z ↔
      ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → q z = u z →
        (∀ᶠ y in 𝓝 z, u y ≤ q y) → SubsolutionAt q l L B z := by
  constructor
  · intro h q hq he hle
    apply h q hq
    filter_upwards [hle] with y hy
    change u y - q y ≤ u z - q z
    rwa [he, sub_self, sub_nonpos]
  · intro h q hq hmax
    let c := u z - q z
    have he : q z + c = u z := add_sub_cancel _ _
    have hle : ∀ᶠ y in 𝓝 z, u y ≤ q y + c := by
      filter_upwards [hmax] with y hy
      rw [add_comm]
      exact sub_le_iff_le_add.mp hy
    have hs := h (fun y ↦ q y + c) (hq.add contDiffAt_const) he hle
    have hd : fderiv ℝ (fun y ↦ q y + c) = fderiv ℝ q :=
      funext fun _ ↦ fderiv_add_const c
    unfold SubsolutionAt at hs ⊢
    rwa [hd] at hs

variable [FiniteDimensional ℝ E] {s : Set E} {u : E → ℝ} {l L B : ℝ}

/-- If a closed ball lies in the domain and contains a maximum in its
interior, then its centre is also a maximum. -/
theorem visc_maximum_at_center (hs : IsOpen s) (hu : ContinuousOn u s)
    (hl : 0 < l) (hop : ∀ z ∈ s, UpperAt u l L B z)
    {p y : E} {R : ℝ} (hdom : closedBall y R ⊆ s) (hp : dist p y < R)
    (hmax : ∀ z ∈ s, u z ≤ u p) : u y = u p := by
  have hR : 0 < R := (dist_nonneg.trans_lt hp)
  have hy : y ∈ s := hdom (mem_closedBall_self hR.le)
  refine le_antisymm (hmax _ hy) (le_of_not_gt ?_)
  intro hlow
  let ε := (u p - u y) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hc := hu.continuousAt (hs.mem_nhds hy)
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
    (hu.mono hdom).add hcbar.continuousOn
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
  exact visc_barrier_exclusion (hop z (hdom hz))
    hl hε ha hr hzr hzR.le hgap' hlcl

/-- Local propagation. The coefficient bounds need only hold in this chart. -/
theorem visc_maximum_neighborhood (hs : IsOpen s) (hu : ContinuousOn u s)
    (hl : 0 < l) (hop : ∀ z ∈ s, UpperAt u l L B z)
    {p : E} (hp : p ∈ s) (hmax : ∀ z ∈ s, u z ≤ u p) :
    ∀ᶠ y in 𝓝 p, y ∈ s ∧ u y = u p := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs p hp
  filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy
  have hpy := mem_ball.mp hy
  refine ⟨hsub (mem_ball.mpr (hpy.trans (half_lt_self hr))), ?_⟩
  apply visc_maximum_at_center hs hu hl hop (R := r/2) _ (by rwa [dist_comm]) hmax
  intro z hz
  apply hsub
  rw [mem_ball]
  linarith only [dist_triangle z y p, mem_closedBall.mp hz, hpy]

/-- Strong maximum principle for continuous viscosity subsolutions. -/
theorem visc_strong_maximum (hs : IsOpen s) (hc : IsPreconnected s)
    (hu : ContinuousOn u s) (hl : 0 < l) (hop : ∀ z ∈ s, UpperAt u l L B z)
    {x : E} (hx : x ∈ s) (hmax : ∀ z ∈ s, u z ≤ u x) :
    ∀ y ∈ s, u y = u x := by
  let U := {p | p ∈ s ∧ u p = u x}
  let V := {p | p ∈ s ∧ u p < u x}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hmp : ∀ z ∈ s, u z ≤ u p := fun z hz ↦ (hmax z hz).trans_eq hp.2.symm
    filter_upwards [visc_maximum_neighborhood hs hu hl hop hp.1 hmp] with y hy
    exact ⟨hy.1, hy.2.trans hp.2⟩
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hcu := hu.continuousAt (hs.mem_nhds hp.1)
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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]

/-- Strong maximum principle on a connected manifold. The subsolution
inequality and all coefficient bounds are required only on a neighbourhood
of each chart centre. No uniform choice over the atlas is needed. -/
theorem visc_maximum_manifold {f : M → ℝ} (hf : Continuous f)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContinuousOn (localPotential E f p) s ∧ 0 < l ∧
      ∀ z ∈ s, UpperAt (localPotential E f p) l L B z)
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
    have hn := visc_maximum_neighborhood hs hsm hl hop hps hm
    have ht := ((chartAt E p).continuousAt (mem_chart_source E p)).tendsto
    filter_upwards [ht.eventually hn, (chartAt E p).open_source.mem_nhds (mem_chart_source E p)]
      with q hq hsrc
    have he := hq.2.trans hcen
    rwa [localPotential, Function.comp_apply, (chartAt E p).left_inv hsrc] at he
  have hcl : IsClopen U := ⟨isClosed_eq hf continuous_const, ho⟩
  have hall := hcl.eq_univ ⟨x,rfl⟩
  exact fun y ↦ show y ∈ U from hall.symm ▸ mem_univ y

/-- The normalization step for two continuous potentials. Upper tests for
the difference suffice, without pointwise differentiation of either function. -/
theorem visc_normalized_unique [CompactSpace M] [Nonempty M]
    {φ v : M → ℝ} (hφ : Continuous φ) (hv : Continuous v)
    (hnφ : sSup (range φ) = 0) (hnv : sSup (range v) = 0)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContinuousOn (localPotential E (φ-v) p) s ∧ 0 < l ∧
      ∀ z ∈ s, UpperAt (localPotential E (φ-v) p) l L B z) :
    φ = v := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  have hm : IsGreatest (range v) (v x) :=
    ⟨mem_range_self _, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hφ.sub hv).continuousOn
  have he : ∀ y, φ y - v y = φ p - v p :=
    visc_maximum_manifold (hφ.sub hv) hc (x := p) (fun y ↦ hp (mem_univ y))
  have hm' : IsGreatest (range φ) (φ x) := by
    refine ⟨mem_range_self _, ?_⟩
    rintro _ ⟨y,rfl⟩
    have hy : v y ≤ v x := hx (mem_univ y)
    linarith only [he x, he y, hy]
  funext y
  linarith only [he x, he y, hm.csSup_eq.symm.trans hnv, hm'.csSup_eq.symm.trans hnφ]

end MAKH.Strong

