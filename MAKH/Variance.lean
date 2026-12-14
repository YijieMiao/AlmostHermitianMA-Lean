module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mixed variation and the variance of the Hessian

The algebra and integration steps in Section 3.3, valid on any probability
space. Here the test class may consist of smooth vector fields, so the
mixed variation is never extended by fiat to arbitrary L² variations.
These are auxiliary estimates. The geometry producing the second variation
and its error estimate is independent of this module.
-/

open MeasureTheory
open scoped InnerProductSpace Real

namespace MAKH

/-- A mixed variation of a nonnegative quadratic form on a plane.
There is no strict-positivity requirement on either diagonal entry. -/
theorem mixed_variation_sq_le {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have hd : discrim c (2 * b) a ≤ 0 := by
    apply discrim_le_zero
    intro s
    convert h s using 1
    ring
  unfold discrim at hd
  linarith

/-- The two diagonal bounds give the geometric-mean bound on the mixed term,
including when the vertical variation has zero norm. -/
theorem mixed_variation_le {a b c A B v : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c)
    (ha : a ≤ A) (hc : c ≤ B * v) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    |b| ≤ √A * √B * √v := by
  have ha₀ : 0 ≤ a := by simpa using h 0
  have hb : b ^ 2 ≤ A * (B * v) :=
    (mixed_variation_sq_le h).trans <|
      (mul_le_mul_of_nonneg_left hc ha₀).trans
        (mul_le_mul_of_nonneg_right ha (mul_nonneg hB hv))
  rw [mul_assoc, ← Real.sqrt_mul hB, ← Real.sqrt_mul (ha₀.trans ha)]
  exact Real.le_sqrt_of_sq_le ((sq_abs b).le.trans hb)

/-- Scalar cancellation after the test field has been centered.
The case of zero variance is included. -/
theorem variance_sqrt_le {a b c A B δ v : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c)
    (ha : a ≤ A) (hc : c ≤ B * v) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hδ : 0 ≤ δ) (hp : |b + v| ≤ δ * √v) :
    √v ≤ √A * √B + δ := by
  have hb := mixed_variation_le h ha hc hB hv
  rcases (Real.sqrt_nonneg v).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [add_mul, Real.mul_self_sqrt hv]
  linarith only [hb, (le_abs_self (b + v)).trans hp, neg_le_abs b]

section Hilbert

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Subtracting the expectation produces a valid mean-zero test field. -/
theorem centered_integral_eq_zero {f : α → E} (hf : Integrable f μ) :
    (∫ z, (f z - ∫ y, f y ∂μ) ∂μ) = 0 := by
  rw [integral_sub hf (integrable_const _), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, sub_self]

/-- Pairing the original field with its fluctuation gives its variance.
The square-integrability hypothesis justifies separating the two integrals. -/
theorem centered_pairing_eq {f : α → E} (hf : MemLp f 2 μ) :
    (∫ z, ⟪f z, f z - ∫ y, f y ∂μ⟫_ℝ ∂μ) =
      ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ := by
  let m := ∫ y, f y ∂μ
  let Z := fun z => f z - m
  have hZ : MemLp Z 2 μ := hf.sub (memLp_const m)
  have hi : Integrable Z μ := hZ.integrable (by norm_num)
  have hz : (∫ z, Z z ∂μ) = 0 := centered_integral_eq_zero (hf.integrable (by norm_num))
  calc
    _ = ∫ z, (‖Z z‖ ^ 2 + ⟪m, Z z⟫_ℝ) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun z => ?_
      change ⟪f z, Z z⟫_ℝ = _
      have he : f z = Z z + m := (sub_add_cancel _ m).symm
      rw [he, inner_add_left, real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [integral_add hZ.norm.integrable_sq (hi.const_inner m),
        integral_inner hi, hz, inner_zero_right, add_zero]

/-- The Hilbert–Schmidt bound in a real orthonormal basis, from horizontal
and vertical bounds and the error in the mixed variation. The entries of
the two-dimensional quadratic form may depend on both directions.
Here `V` is the class of permitted test fields before imposing zero mean. -/
theorem hs_variance_le_of_mixed {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {S : α → E →L[ℝ] E} (hS : MemLp S 2 μ)
    {A B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (V : Set (α → E))
    (hV : ∀ X : E, ‖X‖ = 1 → (fun z => (S z - ∫ y, S y ∂μ) X) ∈ V)
    (htest : ∀ X : E, ‖X‖ = 1 → ∀ Z ∈ V, MemLp Z 2 μ → (∫ z, Z z ∂μ) = 0 →
      ∃ a b c : ℝ, (∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) ∧
        a ≤ A ∧ c ≤ B * (∫ z, ‖Z z‖ ^ 2 ∂μ) ∧
        |b + ∫ z, ⟪S z X, Z z⟫_ℝ ∂μ| ≤ δ * √(∫ z, ‖Z z‖ ^ 2 ∂μ)) :
    √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂μ) (e i)‖ ^ 2 ∂μ) ≤
      √(Fintype.card ι : ℝ) * (√A * √B + δ) := by
  let Z := fun (i : ι) (z : α) => (S z - ∫ y, S y ∂μ) (e i)
  have hZ (i : ι) : MemLp (Z i) 2 μ :=
    (ContinuousLinearMap.apply ℝ E (e i)).comp_memLp'
      (hS.sub (memLp_const (∫ y, S y ∂μ)))
  have hbound (i : ι) : (∫ z, ‖Z i z‖ ^ 2 ∂μ) ≤ (√A * √B + δ) ^ 2 := by
    have hf : MemLp (fun z => S z (e i)) 2 μ :=
      (ContinuousLinearMap.apply ℝ E (e i)).comp_memLp' hS
    have he (z : α) : Z i z = S z (e i) - ∫ y, S y (e i) ∂μ := by
      dsimp only [Z]
      rw [sub_apply,
        ContinuousLinearMap.integral_apply (hS.integrable (by norm_num))]
    have hmean : (∫ z, Z i z ∂μ) = 0 := by
      simp_rw [he]
      exact centered_integral_eq_zero (hf.integrable (by norm_num))
    have hpair : (∫ z, ⟪S z (e i), Z i z⟫_ℝ ∂μ) = ∫ z, ‖Z i z‖ ^ 2 ∂μ := by
      simp_rw [he]
      exact centered_pairing_eq hf
    obtain ⟨a, b, c, hq, ha, hc, hp⟩ := htest (e i) (e.norm_eq_one i)
      (Z i) (hV (e i) (e.norm_eq_one i)) (hZ i) hmean
    change |b + ∫ z, ⟪S z (e i), Z i z⟫_ℝ ∂μ| ≤ _ at hp
    rw [hpair] at hp
    have hv : 0 ≤ ∫ z, ‖Z i z‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    exact (Real.sqrt_le_iff.mp (variance_sqrt_le hq ha hc hB hv hδ hp)).2
  change √(∫ z, ∑ i, ‖Z i z‖ ^ 2 ∂μ) ≤ _
  rw [integral_finsetSum _ (fun i _ => (hZ i).norm.integrable_sq)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- In a probability space the first moment of the length is bounded by
its root mean square. This is also valid for the zero field. -/
theorem first_moment_le_rms {Z : α → E} (hZ : MemLp Z 2 μ) :
    (∫ z, ‖Z z‖ ∂μ) ≤ √(∫ z, ‖Z z‖ ^ 2 ∂μ) := by
  let m := ∫ z, ‖Z z‖ ∂μ
  have h₁ := (hZ.integrable (by norm_num)).norm
  have h₂ := hZ.norm.integrable_sq
  have h : 0 ≤ ∫ z, (‖Z z‖ ^ 2 - 2 * m * ‖Z z‖ + m ^ 2) ∂μ :=
    integral_nonneg fun z => by
      change (0 : ℝ) ≤ _
      nlinarith only [sq_nonneg (‖Z z‖ - m)]
  have hsub : Integrable (fun z => ‖Z z‖ ^ 2 - 2 * m * ‖Z z‖) μ :=
    h₂.sub (h₁.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _),
    integral_sub h₂ (h₁.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  apply Real.le_sqrt_of_sq_le
  change m ^ 2 ≤ _
  change 0 ≤ _ - 2 * m * m + m ^ 2 at h
  linarith only [h]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- Estimate the vertical second variation, with `q = r p'(r)` and
`C = 3 C_*`. The term with coefficient β is discarded only after
establishing the sign from p and q. -/
theorem vertical_variation_le {S : α → E →L[ℝ] E} {Z : α → E} (hZ : MemLp Z 2 μ)
    {p q r L B C P : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hr : 0 < r) (hL : 0 ≤ L) (hS : ∀ᵐ z ∂μ, ‖S z‖ ≤ C * L)
    (hP : 0 ≤ P) (hPB : P ≤ (1 + B) * ∫ z, ‖Z z‖ ^ 2 ∂μ) (v : ℝ) :
    L * r ^ 2 * (p * P / r ^ 2 + (q + p ^ 2 - 2 * p) * v ^ 2)
      - (∫ z, ⟪S z (Z z), Z z⟫_ℝ ∂μ) ≤
      (2 * (1 + B) + C) * L * ∫ z, ‖Z z‖ ^ 2 ∂μ := by
  have hβ : q + p ^ 2 - 2 * p ≤ 0 := by
    nlinarith only [hq, mul_le_mul_of_nonneg_right hp' hp]
  have hc : L * r ^ 2 * (p * P / r ^ 2 + (q + p ^ 2 - 2 * p) * v ^ 2)
      ≤ L * (2 * ((1 + B) * ∫ z, ‖Z z‖ ^ 2 ∂μ)) := by
    rw [mul_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hβ (sq_nonneg v)))).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hp' hPB hP (by norm_num)) hL)
  have hi : ‖∫ z, ⟪S z (Z z), Z z⟫_ℝ ∂μ‖ ≤ ∫ z, C * L * ‖Z z‖ ^ 2 ∂μ := by
    apply norm_integral_le_of_norm_le (hZ.norm.integrable_sq.const_mul (C * L))
    filter_upwards [hS] with z hz
    rw [Real.norm_eq_abs, sq, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (norm_nonneg _))
  rw [Real.norm_eq_abs, integral_const_mul] at hi
  linarith only [hc, (neg_le_abs _).trans hi]

omit [CompleteSpace E] in
/-- Integrate the pointwise endpoint error and combine it with the mixed
cost. No interchange of conditionally convergent integrals is used. -/
theorem polar_error_le {S : α → E →L[ℝ] E} (hS : MemLp S 2 μ)
    (X : E) {Z : α → E} (hZ : MemLp Z 2 μ)
    {F : α → ℝ} (hF : Integrable F μ) {b K T : ℝ} (hT : 0 ≤ T)
    (he : ∀ᵐ z ∂μ, |F z - ⟪S z X, Z z⟫_ℝ| ≤ T * ‖Z z‖)
    (hb : |b| ≤ K * √(∫ z, ‖Z z‖ ^ 2 ∂μ)) :
    |b - (∫ z, F z ∂μ) + ∫ z, ⟪S z X, Z z⟫_ℝ ∂μ| ≤
      (K + T) * √(∫ z, ‖Z z‖ ^ 2 ∂μ) := by
  have hf : MemLp (fun z => S z X) 2 μ :=
    (ContinuousLinearMap.apply ℝ E X).comp_memLp' hS
  have hi : Integrable (fun z => ⟪S z X, Z z⟫_ℝ) μ := by
    apply (hf.norm.integrable_mul hZ.norm).mono'
      (hf.aestronglyMeasurable.inner (𝕜 := ℝ) hZ.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
  have he' : ‖∫ z, F z - ⟪S z X, Z z⟫_ℝ ∂μ‖ ≤ ∫ z, T * ‖Z z‖ ∂μ := by
    apply norm_integral_le_of_norm_le (((hZ.integrable (by norm_num)).norm).const_mul T)
    simpa only [Real.norm_eq_abs] using he
  rw [integral_sub hF hi, Real.norm_eq_abs, integral_const_mul] at he'
  rw [show ∀ a b c : ℝ, a - b + c = a - (b - c) from fun a b c => by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add hb
    (he'.trans (mul_le_mul_of_nonneg_left (first_moment_le_rms hZ) hT)))

/-- Scaled form for the manuscript, with an explicit constant independent
of the maximizing pair. The test data are the horizontal variation, the
vertical cost parameters, the mixed cost and the endpoint mixed derivative.
The geometric comparison and the endpoint estimates are inputs here. -/
theorem hs_variance_le_of_variations {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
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
      √(Fintype.card ι : ℝ) * (√A * √(2 * (1 + B) + C) + K + T) * L * ε := by
  refine (hs_variance_le_of_mixed e hS (A := A * L * ε ^ 2)
    (B := (2 * (1 + B) + C) * L) (δ := K * L * r + T * L * r)
    (by positivity) (by positivity) V hV ?_).trans ?_
  · intro X hX Z hZV hZ hz
    obtain ⟨a, P, v, b, F, hquad, ha, hP, hPB, hb, hF, hpt⟩ :=
      htest X hX Z hZV hZ hz
    exact ⟨a, _, _, hquad, ha, vertical_variation_le hZ hp hp' hq hr hL hop hP hPB v,
      polar_error_le hS X hZ hF (by positivity) hpt hb⟩
  · have he := hr.le.trans hε
    rw [Real.sqrt_mul (mul_nonneg hA hL), Real.sqrt_mul hA, Real.sqrt_sq he,
      Real.sqrt_mul (show 0 ≤ 2 * (1 + B) + C by positivity)]
    calc
      _ ≤ √(Fintype.card ι : ℝ) *
          (√A * √L * ε * (√(2 * (1 + B) + C) * √L) + (K * L * ε + T * L * ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (add_le_add (mul_le_mul_of_nonneg_left hε (by positivity))
            (mul_le_mul_of_nonneg_left hε (by positivity)))) (by positivity)
      _ = _ := by
        linear_combination
          (√(Fintype.card ι : ℝ) * √A * √(2 * (1 + B) + C) * ε) * Real.sq_sqrt hL

end Hilbert

end MAKH
