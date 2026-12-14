module

public import MAKH.ProfileEuler
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-!
# Smooth representatives of stationary displacements

Compactness of the image of the smaller ball propagates the almost
everywhere identity to the full support of the law. Local inverses on
the larger ball agree by the strict gap, including at endpoints of the
support. Thus the derivative is the ordinary derivative in ℝ.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → E} {ρ : ℝ} {b : ℝ → E}

private theorem local_solution
    (hc : ∀ x, ‖x‖ < ρ → ContDiffAt ℝ ∞ F x)
    (hd : ∀ x, ‖x‖ < ρ → ∃ L : E ≃L[ℝ] E, HasFDerivAt F (L : E →L[ℝ] E) x)
    (hb : ContDiff ℝ ∞ b) {t : ℝ} {x : E} (hx : ‖x‖ < ρ) (he : F x = b t) :
    ∃ v : ℝ → E, ContDiffAt ℝ ∞ v t ∧ ∀ᶠ s in 𝓝 t, ‖v s‖ < ρ ∧ F (v s) = b s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := hd x hx
  have h := hc x hx
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := h.localInverse hL hn
  have hg : ContDiffAt ℝ ∞ g (F x) := h.to_localInverse hL hn
  have hgx : g (F x) = x := h.localInverse_apply_image hL hn
  have hginv : ∀ᶠ y in 𝓝 (F x), F (g y) = y :=
    (h.hasStrictFDerivAt hL hn).eventually_right_inverse
  have hgb : ∀ᶠ y in 𝓝 (F x), ‖g y‖ < ρ :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hgx])
  rw [he] at hg hgb hginv
  exact ⟨g ∘ b, hg.comp t hb.contDiffAt, hb.continuous.continuousAt.eventually (hgb.and hginv)⟩

private theorem smooth_solve [MeasurableSpace E] [BorelSpace E]
    (hc : ∀ x, ‖x‖ < ρ → ContDiffAt ℝ ∞ F x)
    (hd : ∀ x, ‖x‖ < ρ → ∃ L : E ≃L[ℝ] E, HasFDerivAt F (L : E →L[ℝ] E) x)
    (hi : ∀ u v, ‖u‖ < ρ → ‖v‖ < ρ → F u = F v → u = v)
    (hb : ContDiff ℝ ∞ b) :
    ∃ g : ℝ → E, Measurable g ∧ ∀ (t : ℝ) (x : E), ‖x‖ < ρ → F x = b t →
      g t = x ∧ ContDiffAt ℝ ∞ g t ∧ ∀ᶠ s in 𝓝 t, F (g s) = b s := by
  classical
  let S := {t : ℝ | ∃ x, ‖x‖ < ρ ∧ F x = b t}
  let g : ℝ → E := fun t => if ht : t ∈ S then Classical.choose ht else 0
  have huniq (t : ℝ) (x : E) (hx : ‖x‖ < ρ) (he : F x = b t) : g t = x := by
    have ht : t ∈ S := ⟨x, hx, he⟩
    dsimp only [g]
    rw [dite_eq_left ht]
    exact hi _ _ (Classical.choose_spec ht).1 hx ((Classical.choose_spec ht).2.trans he.symm)
  have hloc (t : ℝ) (ht : t ∈ S) :
      ContDiffAt ℝ ∞ g t ∧ ∀ᶠ s in 𝓝 t, s ∈ S ∧ F (g s) = b s := by
    obtain ⟨x, hx, he⟩ := ht
    obtain ⟨v, hv, hs⟩ := local_solution hc hd hb hx he
    have hgv : g =ᶠ[𝓝 t] v := hs.mono fun s h => huniq s _ h.1 h.2
    refine ⟨hv.congr_of_eventuallyEq hgv, ?_⟩
    filter_upwards [hs, hgv] with s h h'
    exact ⟨⟨_, h.1, h.2⟩, (congrArg F h').trans h.2⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht =>
    (hloc t ht).2.mono fun _ h => h.1
  have hgc : ContinuousOn g S := fun t ht => (hloc t ht).1.continuousAt.continuousWithinAt
  have he : S.piecewise g (fun _ => 0) = g := by
    ext t
    by_cases ht : t ∈ S <;> simp [ht, g]
  refine ⟨g, he ▸ hgc.measurable_piecewise continuousOn_const ho.measurableSet, ?_⟩
  intro t x hx h
  have ht : t ∈ S := ⟨x, hx, h⟩
  exact ⟨huniq t x hx h, (hloc t ht).1, (hloc t ht).2.mono fun _ hs => hs.2⟩

private theorem solve_support [MeasurableSpace E] [BorelSpace E]
    {μ : Measure ℝ} {h : ℝ → E} {r : ℝ} (hr : r < ρ)
    (hc : ∀ x, ‖x‖ < ρ → ContDiffAt ℝ ∞ F x)
    (hd : ∀ x, ‖x‖ < ρ → ∃ L : E ≃L[ℝ] E, HasFDerivAt F (L : E →L[ℝ] E) x)
    (hi : ∀ u v, ‖u‖ < ρ → ‖v‖ < ρ → F u = F v → u = v)
    (hb : ContDiff ℝ ∞ b) (hh : ∀ᵐ t ∂μ, ‖h t‖ ≤ r) (hel : ∀ᵐ t ∂μ, F (h t) = b t) :
    ∃ g : ℝ → E, Measurable g ∧ g =ᵐ[μ] h ∧ ∀ t ∈ μ.support, ‖g t‖ ≤ r ∧
      ContDiffAt ℝ ∞ g t ∧ ∀ᶠ s in 𝓝 t, F (g s) = b s := by
  obtain ⟨g, hgm, hsol⟩ := smooth_solve hc hd hi hb
  have hball : ContinuousOn F (Metric.closedBall (0 : E) r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (hc x (hx.trans_lt hr)).continuousAt.continuousWithinAt
  have hs := (isCompact_closedBall (0 : E) r).image_of_continuousOn hball
  have hmem : ∀ᵐ t ∂μ, b t ∈ F '' Metric.closedBall (0 : E) r := by
    filter_upwards [hh, hel] with t ht he
    exact ⟨h t, by rwa [Metric.mem_closedBall, dist_zero_right], he⟩
  have hsub := Measure.support_subset_of_isClosed (μ := μ)
    (hs.isClosed.preimage hb.continuous) hmem
  refine ⟨g, hgm, ?_, ?_⟩
  · filter_upwards [hh, hel] with t ht he
    exact (hsol t _ (ht.trans_lt hr) he).1
  · intro t ht
    obtain ⟨x, hx, he⟩ := hsub ht
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨heq, hcd, hloc⟩ := hsol t x (hx.trans_lt hr) he
    exact ⟨heq.symm ▸ hx, hcd, hloc⟩

omit [FiniteDimensional ℝ E] in
private theorem gap_injective {G : E → E} {K c : ℝ} (hc : 0 < c) (hgap : K < c)
    {u v : E} (h : ‖G u - G v‖ ≤ K * ‖u - v‖)
    (he : c • u - G u = c • v - G v) : u = v := by
  by_contra huv
  have he' : c • (u - v) = G u - G v := by
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub]
    exact he
  rw [← he', norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
  exact (mul_lt_mul_of_pos_right hgap (norm_pos_iff.mpr (sub_ne_zero.mpr huv))).not_ge h

omit [FiniteDimensional ℝ E] in
private theorem deriv_bound {G : E → E} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    {u : E} (hu : ‖u‖ < ρ) : ‖fderiv ℝ G u‖ ≤ K := by
  have hLip : LipschitzOnWith ⟨K,hK⟩ G (Metric.ball (0 : E) ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Metric.mem_ball, dist_zero_right] at hx hy
    rw [dist_eq_norm, dist_eq_norm]
    exact hg x y hx.le hy.le
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])) hLip

private theorem derivative_equiv {G : E → E} {c K : ℝ} (hc : 0 < c) (hgap : K < c)
    {u : E} (hG : DifferentiableAt ℝ G u) (hg : ‖fderiv ℝ G u‖ ≤ K) :
    ∃ L : E ≃L[ℝ] E,
      HasFDerivAt (fun w => c • w - G w) (L : E →L[ℝ] E) u := by
  let T := c • ContinuousLinearMap.id ℝ E - fderiv ℝ G u
  have hi : Function.Injective T.toLinearMap := by
    intro x y h
    apply gap_injective (G := fderiv ℝ G u) hc hgap _ h
    rw [← map_sub]
    exact ((fderiv ℝ G u).le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
  exact ((hasFDerivAt_id (𝕜 := ℝ) u).fun_const_smul c).fun_sub hG.hasFDerivAt

/-- The smooth representative satisfies the Euler equation on the support
and the differentiated Euler equation with the full gap bound. For the
profile set q = pL, G = DU, and r to the supremum bound 2√P/σ. -/
theorem smooth_euler_ode [MeasurableSpace E] [BorelSpace E]
    {μ : Measure ℝ} {h : ℝ → E} {r q B K : ℝ} {G : E → E} {ℓ a : E}
    (hr : r < ρ) (hq : 0 < q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ q * (1+B))
    (hG : ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : ∀ᵐ t ∂μ, ‖h t‖ ≤ r)
    (hel : ∀ᵐ t ∂μ, G (h t) = ℓ + q • ((1+B) • h t - B • (t • a))) :
    ∃ g : ℝ → E, Measurable g ∧ g =ᵐ[μ] h ∧
      ∀ t ∈ μ.support, ‖g t‖ ≤ r ∧ ContDiffAt ℝ ∞ g t ∧
        G (g t) = ℓ + q • ((1+B) • g t - B • (t • a)) ∧
        (q * (1+B)) • deriv g t - fderiv ℝ G (g t) (deriv g t) = (q * B) • a ∧
        ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ := by
  let c := q * (1+B)
  let F := fun x => c • x - G x
  let b := fun t : ℝ => t • ((q * B) • a) - ℓ
  have hc : 0 < c := by unfold c; positivity
  have hk : K < c := by dsimp only [c] at *; linarith
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcd (x : E) (hx : ‖x‖ < ρ) : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.const_smul c).sub (hG x hx)
  have hd (x : E) (hx : ‖x‖ < ρ) :=
    derivative_equiv hc hk ((hG x hx).differentiableAt hn) (deriv_bound hK hg hx)
  have hi (u v : E) (hu : ‖u‖ < ρ) (hv : ‖v‖ < ρ) : F u = F v → u = v :=
    gap_injective hc hk (hg u v hu.le hv.le)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have he (x : E) (t : ℝ) : F x = b t ↔ G x = ℓ + q • ((1+B) • x - B • (t • a)) := by
    dsimp only [F, b, c]
    rw [smul_sub, smul_comm t (q * B), ← mul_smul q (1+B), ← mul_smul q B]
    constructor
    · intro hx
      rw [sub_eq_iff_eq_add.mp hx]
      abel
    · intro hx
      rw [hx]
      abel
  have hfe : ∀ᵐ t ∂μ, F (h t) = b t := hel.mono fun t ht => (he _ t).mpr ht
  obtain ⟨g, hgm, hgh, hsol⟩ := solve_support hr hcd hd hi hb hh hfe
  refine ⟨g, hgm, hgh, ?_⟩
  intro t ht
  obtain ⟨hgt, hgc, hloc⟩ := hsol t ht
  have hx := hgt.trans_lt hr
  have hdg := (hgc.differentiableAt hn).hasDerivAt
  have hdF := ((hasFDerivAt_id (𝕜 := ℝ) (g t)).fun_const_smul c).fun_sub
    ((hG _ hx).differentiableAt hn).hasFDerivAt
  have hb' : HasDerivAt b ((q * B) • a) t := by
    simpa only [b, one_smul] using
      (((hasDerivAt_id' t).smul_const ((q*B) • a)).sub_const ℓ)
  have heq : F ∘ g =ᶠ[𝓝 t] b := hloc
  have hder : c • deriv g t - fderiv ℝ G (g t) (deriv g t) = (q * B) • a :=
    ((hdF.comp_hasDerivAt t hdg).congr_of_eventuallyEq
      (show b =ᶠ[𝓝 t] F ∘ g from heq.symm)).unique hb'
  refine ⟨hgt, hgc, (he _ t).mp heq.self_of_nhds, hder, ?_⟩
  have hu := ((fderiv ℝ G (g t)).le_opNorm (deriv g t)).trans
    (mul_le_mul_of_nonneg_right (deriv_bound hK hg hx) (norm_nonneg _))
  have hv := norm_le_norm_sub_add (c • deriv g t) (fderiv ℝ G (g t) (deriv g t))
  rw [hder, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
    abs_of_nonneg (mul_nonneg hq.le hB)] at hv
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1+B)]
  apply le_of_mul_le_mul_right _ hq
  unfold c at hv
  linarith only [hu, hv, mul_le_mul_of_nonneg_right hgap (norm_nonneg (deriv g t))]

end MAKH.Profile
