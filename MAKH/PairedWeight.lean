module

public import MAKH.PairedPolar
public import MAKH.MovingCost
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The weighted cost in the second variation

MA §3.2, lines 1295–1349. In this file `q = r p′(r)`, so the second
normalized derivative of ψ is `q + p² - p`. The convention is shared
by `MAKH.hs_variance_le_of_variations`.
-/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

private theorem sqrt_quadratic {r a b : ℝ} (hr : 0 < r) :
    let d := fun t : ℝ => √(r^2 + 2*t*a + t^2*b)
    d 0 = r ∧ ContDiffAt ℝ 2 d 0 ∧
      deriv d 0 = a/r ∧ deriv (deriv d) 0 = b/r - (a/r)^2/r := by
  let f := fun t : ℝ => r^2 + 2*t*a + t^2*b
  have hc : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hf : f 0 = r ^ 2 := by simp [f]
  have hp : 0 < f 0 := by rw [hf]; positivity
  have hd (s : ℝ) : HasDerivAt f (2*(a+s*b)) s := by
    have hi := hasDerivAt_id' s
    have h := (((hi.const_mul 2).mul_const a).const_add (r ^ 2)).fun_add
      ((hi.fun_mul hi).mul_const b)
    convert h using 1
    · ext t
      unfold f
      ring
    · ring
  let d := fun t => √(f t)
  have hd0 : d 0 = r := by rw [show d 0 = √(f 0) from rfl, hf, Real.sqrt_sq hr.le]
  have hcd : ContDiffAt ℝ 2 d 0 := hc.contDiffAt.sqrt hp.ne'
  have h1 : deriv d =ᶠ[𝓝 0] fun t => (a+t*b) / d t := by
    filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    change deriv (fun t => √(f t)) s = (a+s*b) / √(f s)
    rw [((hd s).sqrt (ne_of_gt hs)).deriv]
    field_simp
  have h2 : deriv d 0 = a/r := by rw [h1.eq_of_nhds,hd0,zero_mul,add_zero]
  refine ⟨hd0,hcd,h2,?_⟩
  have dd := (hcd.differentiableAt (by decide)).hasDerivAt
  have hn : d 0 ≠ 0 := hd0.symm ▸ hr.ne'
  have hu := (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).div dd hn
  change deriv (deriv d) 0 = _
  rw [h1.deriv_eq]
  change deriv ((fun x => a + x * b) / d) 0 = _
  rw [hu.deriv, hd0, h2]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h H Z : ℝ → E} {B r p q m : ℝ} {ψ w : ℝ → ℝ}

/-- The actual radius in an affine displacement variation. -/
def radius (B : ℝ) (h H : ℝ → E) (s : ℝ) : ℝ :=
  √(cost intervalLaw id B (shift h H s))

/-- Normalized first variation of the radius. -/
def speed (B r : ℝ) (h H : ℝ → E) : ℝ := pair B h H / r ^ 2

theorem radius_derivatives (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hr : 0 < r) (hs : cost intervalLaw id B h = r ^ 2) :
    let d := radius B h H
    d 0 = r ∧ ContDiffAt ℝ 2 d 0 ∧
      deriv d 0 = r * speed B r h H ∧
      deriv (deriv d) 0 = cost intervalLaw id B H / r - r * speed B r h H ^ 2 := by
  have he : radius B h H =
      fun t : ℝ => √(r^2 + 2*t*pair B h H + t^2 * cost intervalLaw id B H) := by
    ext t
    rw [radius, cost_shift hh hH, hs]
  obtain ⟨h₀,hc,h₁,h₂⟩ := sqrt_quadratic (a := pair B h H)
    (b := cost intervalLaw id B H) hr
  rw [he]
  refine ⟨h₀,hc,h₁.trans ?_,h₂.trans ?_⟩
  · unfold speed
    field_simp
  · unfold speed
    field_simp

/-- Logarithmic weight and radial penalty on a path. -/
def weighted (m B : ℝ) (ψ w : ℝ → ℝ) (h H : ℝ → E) (s : ℝ) : ℝ :=
  m * Real.exp (w s) * ψ (radius B h H s)

/-- The terms of (3.11) other than the Hessian of log W. -/
def weightForm (B r p q x : ℝ) (h H : ℝ → E) : ℝ :=
  x ^ 2 + 2 * p * x * speed B r h H +
  p * cost intervalLaw id B H / r ^ 2 + (q + p ^ 2 - 2*p) * speed B r h H ^ 2

/-- MA (3.11), with the original integral penalty and a general C² log
weight along a base path. -/
theorem weighted_second (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hr : 0 < r) (hs : cost intervalLaw id B h = r ^ 2)
    (hw : ContDiffAt ℝ 2 w 0) (hψ : ContDiffAt ℝ 2 ψ r)
    (hpos : 0 < ψ r) (hp : p = r * deriv ψ r / ψ r)
    (hq : q + p ^ 2 - p = r ^ 2 * deriv (deriv ψ) r / ψ r) (m : ℝ) :
    ContDiffAt ℝ 2 (weighted m B ψ w h H) 0 ∧
    deriv (deriv (weighted m B ψ w h H)) 0 = m * Real.exp (w 0) * ψ r *
      (deriv (deriv w) 0 + weightForm B r p q (deriv w 0) h H) := by
  obtain ⟨h0,hc,h1,h2⟩ := radius_derivatives hh hH hr hs
  have hψ' : ContDiffAt ℝ 2 ψ (radius B h H 0) := h0.symm ▸ hψ
  constructor
  · exact (contDiffAt_const.mul hw.exp).mul (hψ'.comp 0 hc)
  have h := Moving.cost_second (Φ := id) (l := 1) (b := 0) (q := q + p ^ 2 - p)
    (p := p) m hw hc contDiffAt_id hψ' (by simp) (by simp)
    (by rwa [h0]) (by rwa [h0]) (by rwa [h0]) (by rwa [h0])
  refine h.deriv.trans ?_
  rw [Moving.cost, id_eq, h0, h1, h2, weightForm]
  congr 1
  field_simp
  ring


/-- Exact cancellation of the two normalized leading terms, including
the coefficient of the change of scale. -/
theorem scale_cancel (hh : ContinuousOn h segment) (hr : 0 < r)
    (hs : cost intervalLaw id B h = r ^ 2) (hp : 0 < p)
    {J : E →L[ℝ] E} (ho : ∀ x, ‖J x‖ = ‖x‖) (hsk : ∀ x, ⟪x,J x⟫ = 0)
    (hj : ∀ X, J (J X) = -X) (ξ : E →L[ℝ] ℝ) (X : E) (q : ℝ) :
    let V := fun (Y : E) (z : ℝ) => Transport.V J ξ p (h z) Y
    weightForm B r p q (ξ X) h (V X) +
      weightForm B r p q (ξ (J X)) h (V (J X)) =
        q / p ^ 2 * (ξ X ^ 2 + ξ (J X) ^ 2) := by
  obtain ⟨hx,hu⟩ := scale_variation hh ho hsk ξ p B X
  obtain ⟨hy,hv⟩ := scale_variation hh ho hsk ξ p B (J X)
  dsimp only
  unfold weightForm speed
  rw [hx,hu,hy,hv,hj,map_neg,hs]
  field_simp
  ring

/-- The cost contribution to the mixed bilinear form divided by D. -/
def mixedForm (B r p q x : ℝ) (h H Z : ℝ → E) : ℝ :=
  p * x * speed B r h Z + p * pair B H Z / r ^ 2 +
  (q + p ^ 2 - 2*p) * speed B r h H * speed B r h Z

/-- The full two-dimensional slice. The vertical coefficient is in the
form needed for the Hilbert–Schmidt variance estimate. -/
theorem weight_shift (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hZ : ContinuousOn Z segment) (B r p q x s : ℝ) :
    weightForm B r p q x h (shift H Z s) =
      weightForm B r p q x h H + 2 * s * mixedForm B r p q x h H Z +
      s ^ 2 * (p * cost intervalLaw id B Z / r ^ 2 +
        (q + p ^ 2 - 2 * p) * speed B r h Z ^ 2) := by
  unfold weightForm mixedForm speed
  rw [cost_shift hH hZ, pair_shift hh hH hZ]
  ring

end MAKH.Paired
