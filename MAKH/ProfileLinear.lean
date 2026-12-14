module

public import MAKH.ProfileLimit

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Real InnerProductSpace

namespace MAKH.Profile

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {ℓ : E} {C ρ B σ : ℝ}
  [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [CompleteSpace E] {h : α → E} {z : α → ℝ}

/-- Admissibility and cost of a linear trial in a unit direction. -/
theorem linear_trial {X : E} {t : ℝ} (hX : ‖X‖ = 1) (ht : 0 < t) (hr : t ≤ ρ)
    (hz : MemLp z 2 μ) (hm : (∫ x, z x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    let u := fun x => (t * z x) • X
    MemLp u 2 μ ∧ (∫ x, u x ∂μ) = 0 ∧ (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) ∧
      coeff μ z u = t • X ∧ cost μ z B u = σ ^ 2 * t ^ 2 := by
  let a := t • X
  have he : (fun x => (t * z x) • X) = (fun x => z x • a) := by
    ext x
    rw [mul_comm t, mul_smul]
  rw [he]
  have ha : ‖a‖ = t := by simp [a, norm_smul, hX, abs_of_pos ht]
  have hco : coeff μ z (fun x => z x • a) = a := by
    unfold coeff
    simp_rw [smul_smul, ← sq]
    rw [integral_smul_const, hs, inv_smul_smul₀ (pow_ne_zero _ hσ.ne')]
  refine ⟨hz.smul (memLp_const (p := ⊤) a), ?_, ?_, hco, ?_⟩
  · rw [integral_smul_const, hm, zero_smul]
  · filter_upwards [hb] with x hx
    rw [norm_smul, Real.norm_eq_abs, ha]
    exact (mul_le_of_le_one_left ht.le hx).trans hr
  · unfold cost
    simp_rw [hco, sub_self, norm_smul, ha, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, hs]
    simp

/-- Upper bound for the weight-normalized quotient. -/
theorem quotient_upper {D : ℝ}
    (hh : MemLp h 2 μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 < D) (hd : cost μ z B h / 2 ≤ D)
    (hi : Integrable (fun x => U (h x)) μ)
    (ht : ∀ v, ‖v‖ ≤ ρ → U v ≤ ⟪ℓ,v⟫_ℝ + C/2 * ‖v‖ ^ 2) :
    (∫ x, U (h x) ∂μ) / D ≤ C := by
  have hh' := hh.integrable (by norm_num)
  have h₁ := hh'.const_inner (𝕜 := ℝ) ℓ
  have h₂ := hh.norm.integrable_sq.const_mul (C/2)
  have hi' : (∫ x, U (h x) ∂μ) ≤ ∫ x, ⟪ℓ,h x⟫_ℝ + C/2 * ‖h x‖ ^ 2 ∂μ :=
    integral_mono_ae hi (h₁.add h₂) (hb.mono fun x hx => ht _ hx)
  rw [integral_add h₁ h₂, integral_inner hh', hm, inner_zero_right, zero_add,
    integral_const_mul] at hi'
  have hn : 0 ≤ ∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hm' := mul_le_mul_of_nonneg_left hd hC
  unfold cost at hm'
  apply (div_le_iff₀ hD).mpr
  linarith only [hi', hm', mul_nonneg hC (mul_nonneg hB hn)]

end MAKH.Profile
