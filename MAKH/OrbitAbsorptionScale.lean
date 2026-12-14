module

public import MAKH.OrbitAbsorption

@[expose] public section
noncomputable section
open Metric Set
namespace MAKH.Profile

/-- Choose a common radius threshold and a common lower threshold on
the weighted peak. The size of the weight and the gradient estimates
have already been fixed when making this choice. -/
theorem absorption_scale {M : Type*} [MetricSpace M] {ρ w₀ D G G₂ : ℝ}
    (hρ : 0 < ρ) (hw₀ : 0 < w₀) (hD : 0 ≤ D) (hG : 0 ≤ G) (hG₂ : 0 ≤ G₂)
    (a d Z : ℝ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ {φ : M → ℝ} {x : M} {K L r t g : ℝ},
      (∀ u, φ u ∈ Icc (-Z) 0) → (∀ u v, |φ u-φ v| ≤ G*dist u v) →
      let W := fun y => Real.exp (profilePhi a d (φ y))
      k < K → w₀ ≤ W x → K * W x ≤ 4 * L → 0 < r → r < δ →
      0 ≤ t → t ≤ 2 * G₂ → g ≤ G₂ →
      D*(r+L⁻¹)*t^2 ≤ 1 ∧ (∀ y, dist x y ≤ 4*r → W y ≤ 2*W x) ∧
      1 ≤ L ∧ t^2 ≤ L ∧ 4*r < ρ ∧ 2*g*(4*r) ≤ 1 := by
  obtain ⟨δ₀,k₀,hδ₀,hk₀,hsmall⟩ := absorption_small hD hw₀ G₂
  let P := fun s => Real.exp (profilePhi a d s)
  have hP : ContinuousOn P (Icc (-Z) 0) := (profilePhi_smooth a d).exp.continuous.continuousOn
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) w₀ hw₀
  let A := (2*G₂)^2 + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min (min δ₀ (ρ/4)) (min (η/(4*G+1)) (1/(8*G₂+1))), max k₀ (4*A/w₀),
    by positivity,lt_max_of_lt_left hk₀,?_⟩
  intro φ x K L r t g hz hl W hK hw hL hr hr' ht ht' hg
  obtain ⟨hk,hk'⟩ := max_lt_iff.mp hK
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₂
  have hK' := hk₀.trans hk
  have h₇ := ((div_lt_iff₀ hw₀).mp hk').trans_le
    ((mul_le_mul_of_nonneg_left hw hK'.le).trans hL)
  have h₈ : A ≤ L := by linarith only [h₇]
  refine ⟨hsmall hk hw hL hr h₃ ht ht',?_,(le_add_of_nonneg_left (sq_nonneg _)).trans h₈,
    (pow_le_pow_left₀ ht ht' 2).trans ((le_add_of_nonneg_right zero_le_one).trans h₈),?_,?_⟩
  · intro y hxy
    have hd : dist (φ x) (φ y) < η := by
      rw [Real.dist_eq]
      linarith only [hl x y,mul_le_mul_of_nonneg_left hxy hG,
        (lt_div_iff₀ (by positivity : 0 < 4*G+1)).mp h₅,hr]
    have he : dist (W x) (W y) < w₀ := hη' _ (hz x) _ (hz y) hd
    rw [Real.dist_eq] at he
    linarith only [(abs_lt.mp he).1,hw]
  · linarith only [h₄]
  · linarith only [(lt_div_iff₀ (by positivity : 0 < 8*G₂+1)).mp h₆,
      mul_le_mul_of_nonneg_right hg hr.le,hr]

end MAKH.Profile
