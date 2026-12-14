module

public import MAKH.ProfileLaw
public import MAKH.ProfileVariation
public import MAKH.ProfileODE

@[expose] public section

/-! MA §3.1 on the actual probability interval. -/

noncomputable section

open Set MeasureTheory
open scoped Real InnerProductSpace ContDiff

namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {G : E → E} {A : ℝ → ℝ} {h : ℝ → E} {B ρ p L K : ℝ}

/-- On the closed interval with normalized Lebesgue measure, the constrained
maximizer admits a smooth representative up to and including both endpoints.
Here A = mWΨ, G = DU, and K bounds the Lipschitz constant of G. -/
theorem max_to_smooth_interval
    (hρ : 0 < ρ) (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ p * L * (1 + B))
    (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hsm : ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : AEStronglyMeasurable h intervalLaw) (hm : (∫ x, h x ∂intervalLaw) = 0)
    (hb : ∀ᵐ x ∂intervalLaw, ‖h x‖ ≤ ρ)
    (hsmall : 2 * √(cost intervalLaw id B h) / √(1/3) ≤ ρ / 2)
    (hA : HasDerivAt A (p * L / 2) (cost intervalLaw id B h))
    (hmax : ∀ u : ℝ → E, Integrable u intervalLaw → (∫ x, u x ∂intervalLaw) = 0 →
      (∀ᵐ x ∂intervalLaw, ‖u x‖ ≤ ρ) →
      (∫ x, U (u x) ∂intervalLaw) - A (cost intervalLaw id B u) ≤
        (∫ x, U (h x) ∂intervalLaw) - A (cost intervalLaw id B h)) :
    let a := coeff intervalLaw id h
    let P := cost intervalLaw id B h
    ∃ (ℓ : E) (g : ℝ → E), Measurable g ∧ g =ᵐ[intervalLaw] h ∧
      (∫ x, ⟪G (g x), g x⟫_ℝ ∂intervalLaw) = p * (L * P) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
        G (g t) = ℓ + (p*L) • ((1+B) • g t - B • (t • a)) ∧
        (p*L*(1+B)) • deriv g t - fderiv ℝ G (g t) (deriv g t) = (p*L*B) • a ∧
        ‖g t‖ ≤ 2 * √P / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ ∧
        ‖deriv g t‖ ≤ 2 * √P / √(1/3) := by
  intro a P
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) (2*ρ)).exists_bound_of_continuousOn
    hG.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
    hU.continuousOn
  have hM' : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M := fun v hv =>
    hM v (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
  have hi : Integrable (fun x => U (h x)) intervalLaw :=
    (integrable_const N).mono' (hU.comp_aestronglyMeasurable hh)
      (hb.mono fun x hx => hN _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx))
  have hh₂ : MemLp h 2 intervalLaw := MemLp.of_bound hh ρ hb
  have hz : MemLp (id : ℝ → ℝ) 2 intervalLaw := intervalLaw_memLp
  have hσ : 0 < √(1/3) := by positivity
  have hs : (∫ x, (id x)^2 ∂intervalLaw) = √(1/3)^2 :=
    intervalLaw_second.trans (Real.sq_sqrt (by norm_num)).symm
  obtain ⟨_, hb', ⟨ℓ, he⟩, hr⟩ := max_to_euler_and_radial hρ hp hL hB hK hgap
    hU hG hDU hM' hg (hz.integrable (by norm_num)) intervalLaw_mean intervalLaw_bound
    hσ hs (hh₂.integrable (by norm_num)) hm hb hi hsmall hA hmax
  obtain ⟨g,hgm,hgh,hsol⟩ := smooth_euler_ode (hsmall.trans_lt (half_lt_self hρ))
    (mul_pos hp hL) hB hK hgap hsm hg hb' he
  rw [intervalLaw_support] at hsol
  refine ⟨ℓ,g,hgm,hgh, ?_, ?_⟩
  · apply Eq.trans _ hr
    apply integral_congr_ae
    filter_upwards [hgh] with x hx
    simp only [hx]
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hsol t ht
  refine ⟨h₂,h₃,h₄,h₁,h₅,h₅.trans ?_⟩
  have ha : √(1/3) * ‖a‖ ≤ √P := (cost_bounds hz hh₂ hσ hs hB).2.2
  have hd : 2 * B / (1+B) ≤ 2 := (div_le_iff₀ (by positivity : 0 < 1+B)).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_right hd (norm_nonneg a)).trans
  apply (le_div_iff₀ hσ).mpr
  linarith only [ha]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Quantitative bound from MA §3.1 before removal of the constraint.
Here k is a positive lower bound for KW(x), and C bounds radial growth. -/
theorem interval_radius_bound {C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hh : MemLp h 2 intervalLaw)
    (hi : Integrable (fun x => U (h x)) intervalLaw)
    (hline : ∀ᵐ x ∂intervalLaw, U (h x) - U 0 ≤ C * ‖h x‖)
    (hlow : k / 4 * cost intervalLaw id B h ≤ (∫ x, U (h x) ∂intervalLaw) - U 0) :
    √(cost intervalLaw id B h) ≤ 4*C/k ∧
    (16*C ≤ k*ρ*√(1/3) → 2*√(cost intervalLaw id B h) / √(1/3) ≤ ρ/2) := by
  let a := (∫ x, ‖h x‖ ∂intervalLaw)
  let P := cost intervalLaw id B h
  have hn := (hh.integrable (by norm_num)).norm
  have hs := hh.norm.integrable_sq
  have hvar : 0 ≤ ∫ x, (‖h x‖ ^ 2 - 2*a*‖h x‖) + a^2 ∂intervalLaw := by
    apply integral_nonneg
    intro x
    change 0 ≤ ‖h x‖ ^ 2 - 2*a*‖h x‖ + a^2
    nlinarith only [sq_nonneg (‖h x‖ - a)]
  have hd : Integrable (fun x => ‖h x‖ ^ 2 - 2*a*‖h x‖) intervalLaw := hs.sub (hn.const_mul _)
  rw [integral_add hd (integrable_const _),
    integral_sub hs (hn.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar
  have hcost : (∫ x, ‖h x‖ ^ 2 ∂intervalLaw) ≤ P :=
    le_add_of_nonneg_right (mul_nonneg hB (integral_nonneg fun _ => sq_nonneg _))
  have ha : a^2 ≤ P := by
    dsimp only [a] at *
    linarith only [hvar, hcost]
  have ha' : a ≤ √P := Real.le_sqrt_of_sq_le ha
  have hu := integral_mono_ae (hi.sub (integrable_const (U 0))) (hn.const_mul C) hline
  simp only [Pi.sub_apply] at hu
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hu
  have hb : k/4 * P ≤ C * √P :=
    hlow.trans (hu.trans (mul_le_mul_of_nonneg_left ha' hC))
  have hr : √P ≤ 4*C/k := by
    rcases (Real.sqrt_nonneg P).eq_or_lt with hx|hx
    · rw [← hx]
      positivity
    apply (le_div_iff₀ hk).mpr
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc, mul_comm k, ← mul_assoc, ← sq, Real.sq_sqrt ((sq_nonneg a).trans ha)]
    linarith
  refine ⟨hr, fun hc => ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < √(1/3))).mpr
  apply le_of_mul_le_mul_left _ hk
  have hd := (le_div_iff₀ hk).mp hr
  change k * (2 * √P) ≤ _
  linarith only [hc,hd]

end MAKH.Profile
