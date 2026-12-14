module

import MAKH

open MeasureTheory
open scoped InnerProductSpace Real

-- MA 1529–1531. Neither diagonal entry needs to be positive.
example (a b c : ℝ) (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) :
    b ^ 2 ≤ a * c :=
  MAKH.mixed_variation_sq_le h

example (a b : ℝ) (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b) : b = 0 := by
  have hc : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * (0 : ℝ) := by simpa using h
  have hs := MAKH.mixed_variation_sq_le hc
  exact sq_eq_zero_iff.mp (le_antisymm (by simpa using hs) (sq_nonneg b))

-- MA 1520–1531.
example (a b c A B v : ℝ) (hq : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c)
    (h₁ : a ≤ A) (h₂ : c ≤ B * v) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    |b| ≤ √A * √B * √v :=
  MAKH.mixed_variation_le hq h₁ h₂ hB hv

-- MA 1580–1585.
example (a b c A B δ v : ℝ) (hq : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c)
    (h₁ : a ≤ A) (h₂ : c ≤ B * v) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hd : 0 ≤ δ) (hp : |b + v| ≤ δ * √v) :
    √v ≤ √A * √B + δ :=
  MAKH.variance_sqrt_le hq h₁ h₂ hB hv hd hp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E]

example [IsProbabilityMeasure μ] {Z : α → E} (hZ : MemLp Z 2 μ) :
    (∫ z, ‖Z z‖ ∂μ) ≤ √(∫ z, ‖Z z‖ ^ 2 ∂μ) :=
  MAKH.first_moment_le_rms hZ

variable [InnerProductSpace ℝ E]

-- MA 1511–1519. Here q stands for r p'(r).
example {S : α → E →L[ℝ] E} {Z : α → E} (hZ : MemLp Z 2 μ)
    {p q r L B C P : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hr : 0 < r) (hL : 0 ≤ L) (hS : ∀ᵐ z ∂μ, ‖S z‖ ≤ C * L)
    (hP : 0 ≤ P) (hPB : P ≤ (1 + B) * ∫ z, ‖Z z‖ ^ 2 ∂μ) (v : ℝ) :
    L * r ^ 2 * (p * P / r ^ 2 + (q + p ^ 2 - 2 * p) * v ^ 2)
      - (∫ z, ⟪S z (Z z), Z z⟫_ℝ ∂μ) ≤
      (2 * (1 + B) + C) * L * ∫ z, ‖Z z‖ ^ 2 ∂μ :=
  MAKH.vertical_variation_le hZ hp hp' hq hr hL hS hP hPB v

variable [IsProbabilityMeasure μ]

-- MA 1536–1576. F is the full endpoint mixed derivative.
example {S : α → E →L[ℝ] E} (hS : MemLp S 2 μ)
    (X : E) {Z : α → E} (hZ : MemLp Z 2 μ)
    {F : α → ℝ} (hF : Integrable F μ) {b K T : ℝ} (hT : 0 ≤ T)
    (he : ∀ᵐ z ∂μ, |F z - ⟪S z X, Z z⟫_ℝ| ≤ T * ‖Z z‖)
    (hb : |b| ≤ K * √(∫ z, ‖Z z‖ ^ 2 ∂μ)) :
    |b - (∫ z, F z ∂μ) + ∫ z, ⟪S z X, Z z⟫_ℝ ∂μ| ≤
      (K + T) * √(∫ z, ‖Z z‖ ^ 2 ∂μ) :=
  MAKH.polar_error_le hS X hZ hF hT he hb

variable [CompleteSpace E]

-- MA 1577–1582.
example (f : α → E) (hf : Integrable f μ) :
    (∫ z, (f z - ∫ y, f y ∂μ) ∂μ) = 0 :=
  MAKH.centered_integral_eq_zero hf

example (f : α → E) (hf : MemLp f 2 μ) :
    (∫ z, ⟪f z, f z - ∫ y, f y ∂μ⟫_ℝ ∂μ) =
      ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ :=
  MAKH.centered_pairing_eq hf

-- MA 1577–1594. Finite real frame, with test fields admissible before centering.
example {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {S : α → E →L[ℝ] E} (hS : MemLp S 2 μ)
    {A B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (V : Set (α → E))
    (hV : ∀ X : E, ‖X‖ = 1 → (fun z => (S z - ∫ y, S y ∂μ) X) ∈ V)
    (htest : ∀ X : E, ‖X‖ = 1 → ∀ Z ∈ V, MemLp Z 2 μ → (∫ z, Z z ∂μ) = 0 →
      ∃ a b c : ℝ, (∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) ∧
        a ≤ A ∧ c ≤ B * (∫ z, ‖Z z‖ ^ 2 ∂μ) ∧
        |b + ∫ z, ⟪S z X, Z z⟫_ℝ ∂μ| ≤ δ * √(∫ z, ‖Z z‖ ^ 2 ∂μ)) :
    √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂μ) (e i)‖ ^ 2 ∂μ) ≤
      √(Fintype.card ι : ℝ) * (√A * √B + δ) :=
  MAKH.hs_variance_le_of_mixed e hS hB hδ V hV htest

-- MA 1507–1594. The diagonal, weight and endpoint estimates are separate inputs.
example {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {S : α → E →L[ℝ] E} (hS : MemLp S 2 μ) {p q L r ε A B C K T : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0) (hL : 0 ≤ L) (hr : 0 < r)
    (hε : r ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hop : ∀ᵐ z ∂μ, ‖S z‖ ≤ C * L) (V : Set (α → E))
    (hV : ∀ X : E, ‖X‖ = 1 → (fun z => (S z - ∫ y, S y ∂μ) X) ∈ V)
    (htest : ∀ X : E, ‖X‖ = 1 → ∀ Z ∈ V, MemLp Z 2 μ → (∫ z, Z z ∂μ) = 0 →
      ∃ (a P v b : ℝ) (F : α → ℝ),
        (∀ s : ℝ, 0 ≤ a + 2 * s * (b - ∫ z, F z ∂μ) + s ^ 2 *
          (L * r ^ 2 * (p * P / r ^ 2 + (q + p ^ 2 - 2 * p) * v ^ 2)
            - ∫ z, ⟪S z (Z z), Z z⟫_ℝ ∂μ)) ∧
        a ≤ A * L * ε ^ 2 ∧ 0 ≤ P ∧ P ≤ (1 + B) * (∫ z, ‖Z z‖ ^ 2 ∂μ) ∧
        |b| ≤ K * L * r * √(∫ z, ‖Z z‖ ^ 2 ∂μ) ∧ Integrable F μ ∧
        ∀ᵐ z ∂μ, |F z - ⟪S z X, Z z⟫_ℝ| ≤ T * L * r * ‖Z z‖) :
    √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂μ) (e i)‖ ^ 2 ∂μ) ≤
      √(Fintype.card ι : ℝ) * (√A * √(2 * (1 + B) + C) + K + T) * L * ε :=
  MAKH.hs_variance_le_of_variations e hS hp hp' hq hL hr hε hA hB hC hK hT hop V hV htest
