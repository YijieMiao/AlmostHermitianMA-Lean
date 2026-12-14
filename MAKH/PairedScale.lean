module

public import MAKH.PairedChoice
public import MAKH.ProfileMax

@[expose] public section

/-!
# From the constrained maximizing pair to the scale estimate

MA §§3.1–3.4. The profile may initially be merely measurable.
The remaining comparison input concerns only the chosen smooth representative.
Neither differentiability nor Euler's equation nor variance is assumed of h.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace MAKH.Paired

open Profile

variable {ρ B m p q r L A C a c ε K G₀ w₀ : ℝ} {ψ : ℝ → ℝ}

theorem penalty_deriv (hr : 0 < r) (hψ : ContDiffAt ℝ 2 ψ r) (hpos : 0 < ψ r)
    (hp : p = r * deriv ψ r / ψ r) (hD : m * Real.exp w₀ * ψ r = L*r^2) :
    HasDerivAt (fun t => m * Real.exp w₀ * ψ (√t)) (p*L/2) (r^2) := by
  have h := (hasDerivAt_id' (r^2)).sqrt (by positivity)
  have hs : HasDerivAt ψ (deriv ψ r) (√(r^2)) := by
    rw [Real.sqrt_sq hr.le]
    exact (hψ.differentiableAt (by simp)).hasDerivAt
  convert (hs.comp (r^2) h).const_mul (m*Real.exp w₀) using 1
  · rfl
  rw [hp,Real.sqrt_sq hr.le]
  field_simp
  linear_combination -(deriv ψ r) * hD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {h : ℝ → V} {u w : V → ℝ} {F : V × V → V} {G : V → V}
  {J : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}

set_option maxHeartbeats 1000000 in
/-- The quantitative estimate 2−p = O(ε), conditional on the paired
horizontal upper bound. The constant is independent of the index when
the displayed geometry and weight bounds are uniform. -/
theorem max_scale_of_horizontal {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (hρ : 0 < ρ) (hr : 0 < r) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hL : 1 ≤ L) (hε : r ≤ ε) (hε' : ε ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hG₀ : 0 ≤ G₀) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hgap : 2*(C*L) ≤ p*L*(1+B)) (hsmall : 2*r/√(1/3) ≤ ρ/2)
    (hn : NormalEndpoint F ρ K) (hzero : ∀ v, ‖v‖ ≤ ρ → F (0,v) = v)
    (ho : ∀ X, ‖J X‖ = ‖X‖)
    (hw : ContDiffAt ℝ 2 w 0) (hξ : ‖fderiv ℝ w 0‖ ≤ a)
    (hψ : ContDiffAt ℝ 2 ψ r) (hpos : 0 < ψ r)
    (hpr : p = r * deriv ψ r / ψ r)
    (hqr : q + p^2 - p = r^2 * deriv (deriv ψ) r / ψ r)
    (hβ : |q+p^2-2*p| ≤ c) (hD : m * Real.exp (w 0) * ψ r = L*r^2)
    (hU : Continuous u) (hG : Continuous G)
    (hu : ∀ v, ‖v‖ < ρ → ContDiffAt ℝ 2 u v)
    (hf : ∀ x, ‖x‖ < ρ → ∀ v, ‖v‖ < ρ → ContDiffAt ℝ 2 (u ∘ F) (x,v))
    (hdu : ∀ v, ‖v‖ ≤ 2*ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hsm : ∀ v, ‖v‖ < ρ → ContDiffAt ℝ ∞ G v)
    (hgrad : ∀ v, ‖v‖ < ρ → ‖G v‖ ≤ G₀)
    (hg : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖G x - G y‖ ≤ C*L * ‖x - y‖)
    (hh : AEStronglyMeasurable h intervalLaw) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hb : ∀ᵐ z ∂intervalLaw, ‖h z‖ ≤ ρ)
    (hs : cost intervalLaw id B h = r^2)
    (hval : (∫ z, u (h z) ∂intervalLaw) - u 0 = L*r^2)
    (hmax : ∀ x : V, ‖x‖ < ρ → ∀ g : ℝ → V, Integrable g intervalLaw →
      (∫ z, g z ∂intervalLaw) = 0 → (∀ᵐ z ∂intervalLaw, ‖g z‖ ≤ ρ) →
      (∫ z, u (F (x,g z)) ∂intervalLaw) - u x ≤
        m * Real.exp (w x) * ψ (√(cost intervalLaw id B g)))
    (hcmp : ∀ g : ℝ → V, g =ᵐ[intervalLaw] h →
      (∀ z ∈ segment, ContDiffAt ℝ ∞ g z) →
      Data m ρ B r p q L u w (u ∘ F) ψ g → Maximizes m ρ B u w (u ∘ F) ψ g →
      Horizontal B r p q L A ε u w F g J d) :
    2 - p ≤ 2 * maxConstant B C (varianceConstant (Fintype.card ι) A B C
      ((2*a+‖d‖/2)*(2/√(1/3))) a c ((C+G₀)*K*(2/√(1/3)))) * ε := by
  have hp₀ := zero_lt_one.trans_le hp
  have hL₀ := zero_lt_one.trans_le hL
  have hsqrt : √(cost intervalLaw id B h) = r := by rw [hs,Real.sqrt_sq hr.le]
  let W := fun t => m * Real.exp (w 0) * ψ (√t)
  have hW : HasDerivAt W (p*L/2) (cost intervalLaw id B h) := by
    rw [hs]
    exact penalty_deriv hr hψ hpos hpr hD
  have hmax' (f : ℝ → V) (hi : Integrable f intervalLaw)
      (hm' : (∫ z, f z ∂intervalLaw) = 0) (hb' : ∀ᵐ z ∂intervalLaw, ‖f z‖ ≤ ρ) :
      (∫ z, u (f z) ∂intervalLaw) - W (cost intervalLaw id B f) ≤
        (∫ z, u (h z) ∂intervalLaw) - W (cost intervalLaw id B h) := by
    have hc := hmax 0 (by simpa using hρ) f hi hm' hb'
    have he : (∫ z, u (F (0,f z)) ∂intervalLaw) = ∫ z, u (f z) ∂intervalLaw :=
      integral_congr_ae (hb'.mono fun z hz => congrArg u (hzero _ hz))
    rw [he] at hc
    unfold W
    rw [hsqrt,hD]
    linarith only [hc,hval]
  obtain ⟨ℓ,g,_,he,_,hall⟩ := max_to_smooth_interval hρ hp₀ hL₀ hB
    (mul_nonneg hC hL₀.le) hgap hU hG hdu hsm hg hh hm hb (by rwa [hsqrt]) hW hmax'
  have hcoeff : coeff intervalLaw id g = coeff intervalLaw id h := by
    unfold coeff
    rw [integral_congr_ae (show (fun z => id z • g z) =ᵐ[intervalLaw] (fun z => id z • h z)
      from he.mono fun _ hz => by simp only [hz])]
  have hcost : cost intervalLaw id B g = r^2 := by
    rw [← hs, cost, cost, hcoeff]
    congr 1
    · exact integral_congr_ae (he.mono fun _ hz => by simp only [hz])
    congr 1
    exact integral_congr_ae (he.mono fun _ hz => by simp only [hz])
  have hgs (z) (hz : z ∈ segment) : ContDiffAt ℝ ∞ g z := (hall z hz).1
  have hgb (z) (hz : z ∈ segment) : ‖g z‖ ≤ 2*r/√(1/3) := by
    rw [← hsqrt]
    exact (hall z hz).2.2.2.1
  have hgin (z) (hz : z ∈ segment) :=
    ((hgb z hz).trans hsmall).trans_lt (half_lt_self hρ)
  have hgm := (integral_congr_ae he).trans hm
  have hgv : (∫ z, u (g z) ∂intervalLaw) - u 0 = L*r^2 := by
    rw [integral_congr_ae (show (fun z => u (g z)) =ᵐ[intervalLaw] (fun z => u (h z))
      from he.mono fun _ hz => congrArg u hz)]
    exact hval
  have hd : Data m ρ B r p q L u w (u ∘ F) ψ g :=
    ⟨hρ,fun z hz => (hgs z hz).continuousAt.continuousWithinAt,
      fun z hz => (hgb z hz).trans hsmall,hgm,hr,hcost,hw,hu _ (by simpa using hρ),
      hf,hψ,hpos,hpr,hqr,hD⟩
  have hmaxg : Maximizes m ρ B u w (u ∘ F) ψ g := by
    constructor
    · have hi : (∫ z, (u ∘ F) (0,g z) ∂intervalLaw) = ∫ z, u (g z) ∂intervalLaw :=
        integral_congr_ae (ae_segment.mono fun z hz => congrArg u (hn.1 _ (hgin z hz)))
      rw [hi,hgv,hcost,Real.sqrt_sq hr.le,hD]
    · exact fun x hx f hc' hm' hb' _ =>
        hmax x hx f (law_int hc') hm' (ae_segment.mono fun z hz => (hb' z hz).le)
  have hop (z) (hz : z ∈ segment) : ‖fderiv ℝ G (g z)‖ ≤ C*L := by
    apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hC hL₀.le)
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (hgin z hz))] with x hx
    exact hg x (g z) hx.le (hgin z hz).le
  have hdu' (v) (hv : ‖v‖ ≤ ρ) := hdu v (by linarith)
  have hsm' (z) (hz : z ∈ segment) : ContDiffAt ℝ 1 G (g z) :=
    (hsm _ (hgin z hz)).of_le (by simp)
  have hvar := variance_of_horizontal e hd hmaxg hn ho hp hp' hq hL hε hA hB hC
    (by positivity : 0 ≤ 2/√(1/3)) hK hG₀ ha hc hξ hβ
    (fun z hz => by rw [div_mul_eq_mul_div];exact hgb z hz)
    (fun z hz => hu _ (hgin z hz)) hdu' hsm' (fun z hz => hgrad _ (hgin z hz))
    hop (hcmp g he hgs hd hmaxg)
  refine scale_bound_from_variance (h := g) (ℓ := ℓ) (G := G) (V := 2/√(1/3))
    (U := u) e hp hp' hL₀ hr hB hC (by positivity) ?_ (hr.le.trans hε) hε'
    hgm hcost hgv hdu' hg (fun z hz => (hgin z hz).le) ?_
    (fun z hz => (hgs z hz).of_le (by simp)) ?_ hsm' ?_ ?_ hvar
  · unfold varianceConstant
    dsimp only
    positivity
  · rw [hcoeff]
    exact fun z hz => (hall z hz).2.1
  · intro z hz
    rw [div_mul_eq_mul_div,← hsqrt]
    exact (hall z hz).2.2.2.2.2
  · exact fun z hz => (mul_le_mul_of_nonneg_left (hop z hz) zero_le_two).trans hgap
  · rw [hcoeff]
    exact fun z hz => (hall z hz).2.2.1

end MAKH.Paired
