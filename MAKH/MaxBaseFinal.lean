module

public import MAKH.MaxBaseAttain
public import MAKH.MaxBaseSmall
public import MAKH.MaxBaseTrial
public import MAKH.MaxBaseSmooth

@[expose] public section

/-! MA Lemma 3.1 in moving orthonormal coordinates.
U(x,v) denotes (φ(expₓ(v))-φ(x))/W(x), extended smoothly away from
the admissible ball. The modulus of continuity of its second derivative
is not part of the large-K threshold. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : X → E → ℝ} {θ : ℝ → ℝ} {K B ρ C R L : ℝ}

set_option maxHeartbeats 900000 in
/-- Attainment and comparison on the entire base. The gradient and
Hessian constants concern ordinary Fréchet derivatives in each fibre. -/
theorem moving_center_max (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 8*C+4 < B)
    (h : ∀ x, ContDiff ℝ ∞ (U x)) (h0 : ∀ x, U x 0 = 0)
    (hjU : ContinuousOn (fun z : X × E => U z.1 z.2) (univ ×ˢ closedBall 0 ρ))
    (hj : ContinuousOn (fun z : X × E => Jet.d2 (U z.1) z.2) (univ ×ˢ closedBall 0 ρ))
    (hl : ∀ x v, ‖v‖ ≤ ρ → ‖fderiv ℝ (U x) v‖ ≤ L)
    (hc : ∀ x v, ‖v‖ ≤ ρ → ‖Jet.d2 (U x) v‖ ≤ C*K)
    (hpeak : IsGreatest {v : ℝ | ∃ x e, ‖e‖ = 1 ∧ Jet.d2 (U x) 0 e e = v} K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hgain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) :
    let m := sSup (trialValues U (penalty θ) B ρ)
    K/2 < m ∧ m ≤ 2*C*K ∧
    (∀ x (u : ℝ → E), AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, U x (u t) ∂intervalLaw) ≤ m * penalty θ (cost intervalLaw id B u)) ∧
    ∃ x, ∃ u : Lp E 2 intervalLaw, u ∈ feasible intervalLaw ρ ∧ 0 < cost intervalLaw id B u ∧
      (∫ t, U x (u t) ∂intervalLaw) = m * penalty θ (cost intervalLaw id B u) := by
  have hB' : 0 ≤ B := by linarith
  have hR := (Real.sqrt_nonneg _).trans_lt hr
  obtain ⟨ha',ha⟩ := penalty_increases hR hθ hi hr hp
  have ha₀ : penalty θ 0 = 0 := by simp [penalty]
  have hgap : 2*(C*K) < K/2 * (1+B) := by
    linarith only [mul_lt_mul_of_pos_right hB hK,mul_nonneg hC hK.le,hK]
  have hpeak' (x) (v : E) : Jet.d2 (U x) 0 v v ≤ K * ‖v‖ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv]
    have hp' := norm_pos_iff.mpr hv
    have he : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp'.ne']
    have hu := hpeak.2 (show Jet.d2 (U x) 0 (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) ∈
      {w : ℝ | ∃ y e, ‖e‖ = 1 ∧ Jet.d2 (U y) 0 e e = w} from ⟨x,_,he,rfl⟩)
    simp only [map_smul,_root_.smul_apply,smul_eq_mul] at hu
    field_simp at hu
    linarith only [hu]
  rw [mul_assoc 2 C K]
  exact attain_on_base hρ hB' hK hL hgap (fun x => (h x).continuous) hjU
    (fun x => orbit_lip (h x) (hl x)) (fun x => orbit_midpoint (h x) (by positivity) (hc x))
    ha ha₀ ha' (penalty_unit_limit hR hi) (orbit_strict hρ hK h h0 hpeak.1 hgain)
    (orbit_total_upper hρ hB' (by positivity) h h0 hc ha ha₀)
    (orbit_near_zero hρ hB' (by positivity) (by linarith [mul_pos hK (show 0 < 1+B by linarith)])
      h h0 hj hc hpeak')

theorem moving_peak_exists [Nonempty X] [Nontrivial E] (hρ : 0 < ρ)
    (hj : ContinuousOn (fun z : X × E => Jet.d2 (U z.1) z.2) (univ ×ˢ closedBall 0 ρ)) :
    ∃ K, IsGreatest {v : ℝ | ∃ x e, ‖e‖ = 1 ∧ Jet.d2 (U x) 0 e e = v} K := by
  let _ := FiniteDimensional.proper ℝ E
  have ht : Continuous (fun x : X => Jet.d2 (U x) 0) :=
    hj.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,mem_closedBall_self hρ.le⟩)
  have hu : Continuous (fun z : X × E => Jet.d2 (U z.1) 0 z.2 z.2) :=
    ((ht.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨⟨x,e⟩,⟨_,he⟩,hm⟩ := (isCompact_univ.prod (isCompact_sphere (0:E) 1)).exists_isMaxOn
    (univ_nonempty.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))) hu.continuousOn
  refine ⟨_,⟨x,e,mem_sphere_zero_iff_norm.mp he,rfl⟩,?_⟩
  rintro _ ⟨y,v,hv,rfl⟩
  exact hm (show (y,v) ∈ univ ×ˢ sphere (0:E) 1 from ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hv⟩)

/-- The upper scale 4L/K is independent of the higher derivatives of the potential. -/
theorem moving_scale_vanishes {k r : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (hr : ∀ᶠ j in atTop, 0 ≤ r j ∧ r j ≤ 4*L/k j) :
    Tendsto r atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hk) (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)

end MAKH.Profile
