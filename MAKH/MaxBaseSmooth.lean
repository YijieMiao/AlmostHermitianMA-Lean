module

public import MAKH.MaxBasePenalty
public import MAKH.MaxBaseTaylor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {θ : ℝ → ℝ} {K B ρ C R L m : ℝ}

set_option maxHeartbeats 1000000 in
theorem every_maximizer_smooth (hρ : 0 < ρ) (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 8*C+4 < B) (hlarge : 16*L ≤ K*ρ*√(1/3))
    (h : ContDiff ℝ ∞ U) (h0 : U 0 = 0)
    (hl : ∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ U v‖ ≤ L)
    (hc : ∀ v, ‖v‖ ≤ ρ → ‖Jet.d2 U v‖ ≤ C*K)
    (hθ : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : √((1+B)*ρ^2) < R)
    (hp : ∀ r ∈ Ioc 0 √((1+B)*ρ^2), θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r))
    (hm : K/2 < m)
    (hmax : ∀ u : ℝ → E, AEStronglyMeasurable u intervalLaw →
      (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
      (∫ t, U (u t) ∂intervalLaw) ≤ m * penalty θ (cost intervalLaw id B u))
    {u : ℝ → E} (hu : AEStronglyMeasurable u intervalLaw)
    (hz : (∫ t, u t ∂intervalLaw) = 0) (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ)
    (hpos : 0 < cost intervalLaw id B u)
    (he : (∫ t, U (u t) ∂intervalLaw) = m * penalty θ (cost intervalLaw id B u)) :
    let P := cost intervalLaw id B u
    let a := coeff intervalLaw id u
    let p := 2-θ √P
    let D := m * Real.exp (-gaugeI θ √P)
    √P ≤ 4*L/K ∧ K/4 ≤ D ∧
    ∃ (ℓ : E) (g : ℝ → E), Measurable g ∧ g =ᵐ[intervalLaw] u ∧
      (∫ t, ⟪orbitGrad U (g t), g t⟫_ℝ ∂intervalLaw) = p * (D * P) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
        orbitGrad U (g t) = ℓ + (p*D) • ((1+B) • g t - B • (t • a)) ∧
        (p*D*(1+B)) • deriv g t - fderiv ℝ (orbitGrad U) (g t) (deriv g t) = (p*D*B) • a ∧
        ‖g t‖ ≤ 2 * √P / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ ∧
        ‖deriv g t‖ ≤ 2 * √P / √(1/3) := by
  intro P a p D
  have hP : 0 < P := hpos
  have hB' : 0 ≤ B := by linarith
  have hh : MemLp u 2 intervalLaw := MemLp.of_bound hu ρ hb
  have hP' : P ≤ (1+B)*ρ^2 := (profile_cost_range hB' hh hb).2
  have hs := Real.sqrt_le_sqrt hP'
  have hs' := Real.sqrt_pos.mpr hP
  have hR := hs'.trans (hs.trans_lt hr)
  have ha := (penalty_increases hR hθ hi hr (fun t ht => (hp t ht).2)).2
    0 P le_rfl hP.le hP'
  rw [show penalty θ 0 = 0 by simp [penalty],sub_zero,sub_zero] at ha
  have hD : m * penalty θ P = D*P := by unfold D penalty; ring
  have hlow : K/4 * P ≤ D*P := by
    linarith only [hD,mul_le_mul_of_nonneg_left ha (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_right hm.le hP.le]
  have hD' := le_of_mul_le_mul_right hlow hP
  have hl' := orbit_lip h hl
  have hline : ∀ᵐ t ∂intervalLaw, U (u t) - U 0 ≤ L * ‖u t‖ := by
    filter_upwards [hb] with t ht
    have h' := hl' _ 0 ht (by simpa using hρ.le)
    rw [sub_zero,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans h'
  have hiu := profile_integrable h.continuous hu hb
  have hh' := interval_radius_bound (ρ:=ρ) hK hL hB' hh hiu hline (by
    rw [h0,sub_zero,he,hD]
    exact hlow)
  have hp' : 1 ≤ p := by unfold p; linarith only [(hp _ ⟨hs',hs⟩).1]
  have hn : 0 < D := by linarith
  have hgap : 2*(C*K) ≤ p*D*(1+B) := by
    have h₁ : K/4 ≤ p*D := hD'.trans (le_mul_of_one_le_left hn.le hp')
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+B by linarith),
      mul_lt_mul_of_pos_right hB hK,hK]
  have hd : HasDerivAt (fun t => m * penalty θ t) (p*D/2) P := by
    have hh'' := penalty_derivative (M:=m) (L:=D) hθ hi (r:=√P)
      ⟨hs',hs.trans_lt hr⟩ (by rw [Real.sq_sqrt hP.le]; exact hD)
    rwa [Real.sq_sqrt hP.le] at hh''
  have hg := orbitGrad_smooth h
  refine ⟨hh'.1,hD',max_to_smooth_interval hρ (by linarith : 0 < p) hn hB'
    (by positivity) hgap h.continuous hg.continuous (fun v _ => orbitGrad_hasFDeriv h v)
    (fun _ _ => hg.contDiffAt) (orbit_grad_lip h hc) hu hz hb (hh'.2 hlarge) hd ?_⟩
  intro v hv hv₁ hv₂
  rw [he, sub_self]
  exact sub_nonpos.mpr (hmax _ hv.aestronglyMeasurable hv₁ hv₂)

end MAKH.Profile
