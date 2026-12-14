module

import MAKH

open MeasureTheory MAKH.Profile
open scoped InnerProductSpace

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h R : α → E} {ρ q B K : ℝ} {a : E} {z : α → ℝ} {G : E → E}

example (s : ℝ) (u : E) :
    residual G q B a s u = G u - q • ((1 + B) • u - B • (s • a)) := rfl

example {s t : ℝ} {u v : E} (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B)) (hg : ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hs : 0 ≤ ⟪residual G q B a s u - residual G q B a t v, u - v⟫_ℝ) :
    ‖u - v‖ ≤ 2 * B / (1 + B) * ‖a‖ * |s - t| :=
  gap_estimate hq hB hgap hg hs

variable [CompleteSpace E]

example (hρ : 0 < ρ) (hR : Integrable R μ)
    (hK : 0 ≤ K) (hRK : ∀ᵐ x ∂μ, ‖R x‖ ≤ K)
    (hsmall : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ / 2) (hv : Stationary μ ρ h R) :
    ∀ᵐ x ∂μ, R x = ∫ y, R y ∂μ :=
  stationary_interior hρ hR hK hRK hsmall hv

example (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0)
    (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1) (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hl : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ D * |z x - z y|) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ D :=
  mean_zero_bound hz hzm hzb hh hm hD hl

example (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : Integrable h μ) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ 2 * B / (1 + B) * ‖a‖ * |z x - z y| :=
  exchange_lipschitz hq hB hgap hg hh hb hR hv

example (hq : 0 < q) (hB : 0 ≤ B)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x)))
    {σ r : ℝ} (hσ : 0 < σ) (ha : σ * ‖a‖ ≤ r) :
    ∀ᵐ x ∂μ, ‖h x‖ ≤ 2 * r / σ :=
  profile_bound hq hB hgap hg hz hzm hzb hh hm hb hR hv hσ ha

example (hρ : 0 < ρ) (hq : 0 < q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ q * (1 + B))
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hR : Integrable (fun x => residual G q B a (z x) (h x)) μ)
    (hv : Stationary μ ρ h (fun x => residual G q B a (z x) (h x)))
    {σ r : ℝ} (hσ : 0 < σ) (ha : σ * ‖a‖ ≤ r) (hr : 2 * r / σ ≤ ρ / 2) :
    ∃ ℓ : E, ∀ᵐ x ∂μ, G (h x) = ℓ + q • ((1+B) • h x - B • (z x • a)) :=
  euler_ae hρ hq hB hK hgap hg hz hzm hzb hh hm hb hR hv hσ ha hr
