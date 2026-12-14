module

public import MAKH.Contact
public import MAKH.Area

@[expose] public section

open Set Metric MeasureTheory
namespace MAKH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gradient_cover {S : Set E} {w : E → ℝ} {r : ℝ}
    (h : ball (0 : E →L[ℝ] ℝ) r ⊆ (fderiv ℝ w) '' S) :
    ball 0 r ⊆ gradient w '' S := by
  intro v hv
  have hv' : InnerProductSpace.toDual ℝ E v ∈ ball (0 : E →L[ℝ] ℝ) r := by
    simpa using hv
  obtain ⟨x, hx, he⟩ := h hv'
  refine ⟨x,hx,?_⟩
  unfold gradient
  rw [he]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply v

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- MA §2.2, relative ABP computation on the contact set in the open ball.
The local determinant bound still needs the geometric matrix estimate.
K is the C⁰ bound, D the Jacobian bound, a the chosen perturbation size.
The volume element here is the fixed Lebesgue measure in the chart. -/
theorem relative_contact {φ v : E → ℝ} {d a K D : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hv : ∀ x ∈ ball (0 : E) 1, -K ≤ v x)
    (hi : IntegrableOn (fun x => φ x - v x) (ball 0 1) μ) :
    let ε := d / (2 * (K + a + 1))
    let w₀ := fun x => φ x - (1 - ε) * v x
    let w := fun x => w₀ x + a * ε * ‖x‖ ^ 2
    ContinuousOn w₀ (closedBall 0 1) → ContDiffOn ℝ 2 w₀ (ball 0 1) →
    IsMinOn w₀ (closedBall 0 1) 0 → w₀ 0 ≤ -d →
    (∀ x ∈ contactSet w (a*ε), |(fderiv ℝ (gradient w) x).det| ≤ D) →
    (a / (4 * (K + a + 1))) ^ Module.finrank ℝ E * μ.real (ball 0 1) *
      d ^ (Module.finrank ℝ E + 1) ≤ 2 * D * ∫ x in ball 0 1, |φ x - v x| ∂μ := by
  intro ε w₀ w hc hs hmin h0 hdet
  have he : 0 < ε := by unfold ε; positivity
  have hq : ContDiff ℝ 2 (fun x : E ↦ a * ε * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hw : ContDiffOn ℝ 2 w (ball 0 1) := hs.add hq.contDiffOn
  have hset := measurableSet_contactSet hw (a * ε)
  obtain ⟨hcov, hpt⟩ := quadratic_contact (mul_pos ha he) hc hs hmin
  have hball : contactSet w (a*ε) ⊆ ball 0 1 := fun _ hx => hx.1
  refine contact_L1 μ hd ha hK hD hset hball
    (fun x hx => hw.contDiffAt (isOpen_ball.mem_nhds (hball hx)))
    (gradient_cover hcov) hdet hi ?_
  intro x hx
  have hh : w x ≤ w 0 + a * ε / 2 := (hpt x hx).2.2
  have hz : w 0 = w₀ 0 := by simp [w]
  have h₁ : w₀ x ≤ w x :=
    le_add_of_nonneg_right (mul_nonneg (mul_pos ha he).le (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left (hv x (hball hx)) he.le
  change φ x - v x ≤ -d + (K + a / 2) * ε
  rw [hz] at hh
  unfold w₀ at h₁ hh h0
  linarith only [hh, h₁, h₂, h0]

end MAKH
