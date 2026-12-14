module

public import MAKH.BTWeighted

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} {u q ρ : E → ℝ}

set_option maxHeartbeats 600000

/-- Endpoint comparison for the weighted masses. Both weights and
potentials are independent of the segment parameter. -/
theorem weighted_mono (J : E →L[ℝ] E) (v : Fin n → E) (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x)
    (hρ : ContinuousOn ρ K)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in K,
      ρ x * (lin (matrix J v (fun y => q y + t * (u y - q y)) x)
        (matrix J v u x - matrix J v q x)).re) :
    (∫ x in K, ρ x * density J v q x) ≤ (∫ x in K, ρ x * density J v u x) := by
  have h := endpoint_mono (weighted_deriv J v hK hu hq hρ) hs
  have h₁ : (fun y => q y + (1:ℝ) * (u y - q y)) = u := by funext y; ring
  simpa only [h₁,zero_mul,add_zero] using h

theorem weighted_anti (J : E →L[ℝ] E) (v : Fin n → E) (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x)
    (hρ : ContinuousOn ρ K)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x in K,
      ρ x * (lin (matrix J v (fun y => q y + t * (u y - q y)) x)
        (matrix J v u x - matrix J v q x)).re) ≤ 0) :
    (∫ x in K, ρ x * density J v u x) ≤ (∫ x in K, ρ x * density J v q x) := by
  have h := endpoint_anti (weighted_deriv J v hK hu hq hρ) hs
  have h₁ : (fun y => q y + (1:ℝ) * (u y - q y)) = u := by funext y; ring
  simpa only [h₁,zero_mul,add_zero] using h

/-- The scalar integral identity is justified separately before
subtracting the baseline energy. -/
theorem mass_energy_of_lin (J : E →L[ℝ] E) (v : Fin n → E) (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      let w := fun y => q y + t * (u y - q y)
      let f := fun x => (lin (matrix J v w x) (matrix J v u x - matrix J v q x)).re
      (∫ x in K, f x) = 0 ∧ 0 ≤ ∫ x in K, u x * f x) :
    (∫ x in K, density J v u x) = (∫ x in K, density J v q x) ∧
    (∫ x in K, (u x - q x) * density J v q x) ≤
      (∫ x in K, u x * density J v u x) - (∫ x in K, q x * density J v q x) := by
  constructor
  · have hc : ContinuousOn (fun _ : E => (1:ℝ)) K := continuousOn_const
    have hz : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x in K,
        1 * (lin (matrix J v (fun y => q y + t * (u y - q y)) x)
          (matrix J v u x - matrix J v q x)).re) = 0 := by
      intro t ht
      simpa only [one_mul] using (hs t ht).1
    simpa only [one_mul] using le_antisymm
      (weighted_anti J v hK hu hq hc (fun t ht => (hz t ht).le))
      (weighted_mono J v hK hu hq hc (fun t ht => (hz t ht).ge))
  · have huc : ContinuousOn u K := fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have hqc : ContinuousOn q K := fun x hx => (hq x hx).continuousAt.continuousWithinAt
    have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    have hden : ContinuousOn (density J v q) K :=
      hdet.comp_continuousOn (matrix_continuousOn J v hq)
    simp only [sub_mul]
    have hui : IntegrableOn (fun x => u x * density J v q x) K volume :=
      (huc.mul hden).integrableOn_compact hK
    have hqi : IntegrableOn (fun x => q x * density J v q x) K volume :=
      (hqc.mul hden).integrableOn_compact hK
    rw [integral_sub hui hqi]
    exact sub_le_sub (weighted_mono J v hK hu hq huc (fun t ht => (hs t ht).2)) le_rfl

end MAKH.BT
