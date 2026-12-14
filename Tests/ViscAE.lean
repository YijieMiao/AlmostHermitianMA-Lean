module

import MAKH

noncomputable section

open MAKH MAKH.Regularize
open MeasureTheory Metric Filter Topology Set Asymptotics Matrix
open scoped RealInnerProductSpace
open MAKH.Frozen MAKH.Perron

variable {E d : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x : E} {l L K r : ℝ}

example {s : Set E} (h : Convex ℝ s) (hc : ContinuousOn u s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, 2 * u ((1/2:ℝ) • x + (1/2:ℝ) • y) ≤ u x + u y) :
    ConvexOn ℝ s u :=
  convex_of_mid h hc hm

example (hc : ContinuousOn u (ball (0:E) r))
    (hk : ∀ x ∈ ball (0:E) r, ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ r →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ConvexOn ℝ (ball (0:E) r) (fun x ↦ K/2 * ‖x‖^2 - u x) :=
  convex_corrected hc hk

example [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hc : ContinuousOn u (ball (0:E) r))
    (hk : ∀ x ∈ ball (0:E) r, ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ r →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ∀ᵐ x ∂μ, x ∈ ball (0:E) r → ∃ (D : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ v w, B v w = B w v) ∧
      (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2 :=
  ae_expansion μ hc hk

example {D : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (he : (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2)
    (v : E) (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ ↦ (t^2)⁻¹ * (u (x+t • v)+u (x-t • v)-2*u x)) (𝓝[>] 0) (𝓝 (B v v)) :=
  central_jet_limit he v hv

variable [Fintype d] [DecidableEq d]

example (e : OrthonormalBasis d ℝ E)
    {G : Matrix d d ℝ → ℝ} (hG : Continuous G)
    (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) (hx : x ∈ ball (0:E) 1)
    {D : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ v w, B v w = B w v)
    (he : (u - Jet.poly x (u x) D B) =o[𝓝 x] fun y ↦ ‖y-x‖^2) :
    G (coeff e B) = 0 :=
  jet_equation e hG hs ht hx hb he

local notation "V" => EuclideanSpace ℝ d
local notation "e₀" => EuclideanSpace.basisFun d ℝ

example {G : Matrix d d ℝ → ℝ} {u : V → ℝ}
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1))
    (hs : IsSubsolution e₀ G u) (ht : IsSupersolution e₀ G u)
    (hk : ∀ x ∈ ball (0:V) (1/8), ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ 1/8 →
      u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2) :
    ∀ᵐ x ∂volume, x ∈ ball 0 (1/8) → ∃ B : V →L[ℝ] V →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) ∧ G (coeff e₀ B) = 0 ∧
      ∀ v, ‖v‖ = 1 → Tendsto (fun t : ℝ ↦
        (t^2)⁻¹ * (u (x+t • v)+u (x-t • v)-2*u x)) (𝓝[>] 0) (𝓝 (B v v)) :=
  ae_level hG hc hs ht hk
