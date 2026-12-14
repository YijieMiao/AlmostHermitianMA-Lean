module

public import MAKH.ProfileEnd
public import MAKH.ProfileInterval

@[expose] public section

/-! The last part of the orbit argument, starting with a measurable
maximizer. No regularity or Euler equation is assumed for that maximizer. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] {U : E → ℝ} {G : E → E} {A : ℝ → ℝ}
  {h : ℝ → E} {B ρ p L K W r ε : ℝ}

def maxConstant (B K W : ℝ) : ℝ :=
  radialConstant B K (2/√(1/3)) (lineConstant (2/√(1/3)) W)

theorem max_scale (b : OrthonormalBasis ι ℝ E)
    (hρ : 0 < ρ) (hp : 1 ≤ p) (hp' : p ≤ 2) (hL : 0 < L) (hr : 0 < r)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgap : 2 * (K*L) ≤ p * L * (1+B))
    (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hsm : ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K*L * ‖u - v‖)
    (hh : AEStronglyMeasurable h intervalLaw) (hm : (∫ x, h x ∂intervalLaw) = 0)
    (hb : ∀ᵐ x ∂intervalLaw, ‖h x‖ ≤ ρ)
    (hs : cost intervalLaw id B h = r^2) (hD : (∫ x, U (h x) ∂intervalLaw) - U 0 = L*r^2)
    (hsmall : 2 * r / √(1/3) ≤ ρ / 2)
    (hA : HasDerivAt A (p * L / 2) (cost intervalLaw id B h))
    (hmax : ∀ u : ℝ → E, Integrable u intervalLaw → (∫ x, u x ∂intervalLaw) = 0 →
      (∀ᵐ x ∂intervalLaw, ‖u x‖ ≤ ρ) →
      (∫ x, U (u x) ∂intervalLaw) - A (cost intervalLaw id B u) ≤
        (∫ x, U (h x) ∂intervalLaw) - A (cost intervalLaw id B h))
    (hvar : √(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
      (b i)‖^2 ∂intervalLaw) ≤ W*L*ε) :
    2 - p ≤ 2 * maxConstant B K W * ε := by
  have hsqrt : √(cost intervalLaw id B h) = r := by rw [hs,Real.sqrt_sq hr.le]
  obtain ⟨ℓ,g,_,he,_,hall⟩ := max_to_smooth_interval hρ (zero_lt_one.trans_le hp)
    hL hB (mul_nonneg hK hL.le) hgap hU hG hDU hsm hg hh hm hb
    (by rwa [hsqrt]) hA hmax
  have hcoeff : coeff intervalLaw id g = coeff intervalLaw id h := by
    unfold coeff
    rw [integral_congr_ae (show (fun z ↦ id z • g z) =ᵐ[intervalLaw] (fun z ↦ id z • h z)
      from he.mono fun _ hgh ↦ by simp only [hgh])]
  have hcost : cost intervalLaw id B g = r^2 := by
    rw [← hs, cost, cost, hcoeff]
    congr 1
    · exact integral_congr_ae (he.mono fun _ hgh ↦ by simp only [hgh])
    congr 1
    exact integral_congr_ae (he.mono fun _ hgh ↦ by simp only [hgh])
  have hinside (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : ‖g z‖ < ρ := by
    have h := (hall z hz).2.2.2.1
    rw [hsqrt] at h
    exact lt_of_le_of_lt (h.trans hsmall) (half_lt_self hρ)
  refine scale_bound_from_variance (h := g) (ℓ := ℓ) (G := G) (V := 2/√(1/3))
    (U := U) b hp hp' hL hr hB hK (by positivity) hW hε hε' ((integral_congr_ae he).trans hm)
    hcost ?_ (fun v hv ↦ hDU v (by linarith)) hg (fun z hz ↦ (hinside z hz).le) ?_
    (fun z hz ↦ (hall z hz).1.of_le (by simp)) ?_
    (fun z hz ↦ (hsm _ (hinside z hz)).of_le (by simp)) ?_ ?_ ?_
  · rw [integral_congr_ae (show (fun z ↦ U (g z)) =ᵐ[intervalLaw] (fun z ↦ U (h z))
      from he.mono fun _ hgh ↦ congrArg U hgh)]
    exact hD
  · rw [hcoeff]
    exact fun z hz ↦ (hall z hz).2.1
  · intro z hz
    have ht := (hall z hz).2.2.2.2.2
    rwa [hsqrt,← div_mul_eq_mul_div] at ht
  · intro z hz
    apply le_trans _ hgap
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hK hL.le)
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (hinside z hz))] with x hx
    exact hg x (g z) hx.le (hinside z hz).le
  · rw [hcoeff]
    exact fun z hz ↦ (hall z hz).2.2.1
  · have heS : (fun z ↦ fderiv ℝ G (g z)) =ᵐ[intervalLaw] (fun z ↦ fderiv ℝ G (h z)) :=
      he.mono fun _ hgh ↦ congrArg _ hgh
    rw [integral_congr_ae heS]
    refine le_trans (le_of_eq (congrArg Real.sqrt (integral_congr_ae ?_))) hvar
    exact he.mono fun _ hgh ↦ by simp only [hgh]

end MAKH.Profile
