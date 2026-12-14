module

public import MAKH.IntrinsicCorrection
public import MAKH.Moving
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Endpoint correction and paired variation fields (MA §3.2)

The derivative D of J along the parallel frame and its derivative DD have
bounds at the first and second powers of r. The endpoint is an actual real
linear isometric equivalence intertwining J(0) with J(1).
-/

noncomputable section

namespace MAKH.Transport

open Set MeasureTheory ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unitary_endpoint [FiniteDimensional ℝ E] {J D DD : ℝ → E →L[ℝ] E} {M K r : ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (DD t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ M * r)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖DD t‖ ≤ K * r ^ 2)
    (hsmall : M * r ≤ 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, (∀ X, J 1 (U X) = U (J 0 X)) ∧
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ M * r / 2 ∧
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap -
        (ContinuousLinearMap.id ℝ E + generator (J 0) (D 0))‖ ≤
        (K / 2 + 3 * M ^ 2 / 4) * r ^ 2 := by
  have hd : ContinuousOn D (Icc 0 1) := fun t ht ↦ (hD t ht).continuousWithinAt
  obtain ⟨u, _, hu⟩ := exists_unitary_transport hJ hj ho hb (increment hD hc) hd hsmall
  obtain ⟨_, h1, h2, h3⟩ := hu 1 (right_mem_Icc.mpr zero_le_one)
  let L : E →ₗᵢ[ℝ] E := ⟨(u 1).toLinearMap, fun X ↦ (h1 X).1⟩
  have hsur : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L hsur, fun X ↦ (h1 X).2, h2, ?_⟩
  rw [one_smul] at h3
  exact h3.trans_eq (by ring)

variable (j : E →L[ℝ] E) (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) (p : ℝ)

/-- First correction, linear in the velocity h when d is the covariant derivative of J. -/
def R : E →L[ℝ] E →L[ℝ] E :=
  (-1/2 : ℝ) • ((compL ℝ E E E).flip j).comp d

theorem R_apply (h : E) : R j d h = generator j (d h) := rfl

/-- Dependence on both the displacement and test vector is linear. -/
def V : E →L[ℝ] E →L[ℝ] E :=
  (-p⁻¹) • (smulRightL ℝ E E ξ - (smulRightL ℝ E E (ξ.comp j)).comp j)

theorem V_apply (h X : E) :
    V j ξ p h X = (-p⁻¹) • (ξ X • h - ξ (j X) • j h) := rfl

def H : E →L[ℝ] E →L[ℝ] E := V j ξ p + R j d

def T (h : E) (U : E →L[ℝ] E) : E →L[ℝ] E :=
  U.comp (ContinuousLinearMap.id ℝ E + V j ξ p h)

theorem variations_mean [CompleteSpace E] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {h : Z → E} (hi : Integrable h μ) (hm : ∫ z, h z ∂μ = 0) (X : E) :
    (∫ z, V j ξ p (h z) ∂μ) = 0 ∧ (∫ z, H j d ξ p (h z) X ∂μ) = 0 := by
  constructor
  · rw [(V j ξ p).integral_comp_comm hi, hm, map_zero]
  · change (∫ z, (H j d ξ p).flip X (h z) ∂μ) = 0
    rw [((H j d ξ p).flip X).integral_comp_comm hi, hm, map_zero]

theorem V_complex {j : E →L[ℝ] E} (hj : ∀ X, j (j X) = -X)
    (ξ : E →L[ℝ] ℝ) (p : ℝ) (h X : E) : j (V j ξ p h X) = V j ξ p h (j X) := by
  simp only [V_apply, map_smul, map_sub, hj, map_neg, smul_neg, neg_smul]
  abel_nf

theorem T_complex {j k : E →L[ℝ] E} (hj : ∀ X, j (j X) = -X) (ξ : E →L[ℝ] ℝ)
    (p : ℝ) (h : E) (U : E →L[ℝ] E) (hU : ∀ X, k (U X) = U (j X)) (X : E) :
    k (T j ξ p h U X) = T j ξ p h U (j X) := by
  change k (U (X + V j ξ p h X)) = U (j X + V j ξ p h (j X))
  rw [hU, map_add j, V_complex hj]

theorem V_bound {j : E →L[ℝ] E} (ho : ∀ X, ‖j X‖ = ‖X‖)
    (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p) (h X : E) :
    ‖V j ξ p h X‖ ≤ (|ξ X| + |ξ (j X)|) * ‖h‖ := by
  rw [V_apply, norm_smul, norm_neg, Real.norm_of_nonneg
    (inv_nonneg.mpr (zero_le_one.trans hp))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, ho, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]

theorem H_bound {j : E →L[ℝ] E} (ho : ∀ X, ‖j X‖ = ‖X‖)
    (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p) (h X : E) :
    ‖H j d ξ p h X‖ ≤ (|ξ X| + |ξ (j X)|) * ‖h‖ + (‖d‖ * ‖h‖ / 2) * ‖X‖ := by
  change ‖V j ξ p h X + generator j (d h) X‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (V_bound ho ξ hp h X) ?_)
  exact ((generator j (d h)).le_opNorm X).trans (mul_le_mul_of_nonneg_right
    ((generator_norm ho).trans (div_le_div_of_nonneg_right (d.le_opNorm h) zero_le_two))
    (norm_nonneg X))

/-- The mixed product of the two first-order changes carries the factor
|ξ(X)|+|ξ(JX)|. The other transport error multiplies X itself. -/
theorem velocity_remainder {j : E →L[ℝ] E} (ho : ∀ X, ‖j X‖ = ‖X‖)
    (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p) (h X : E)
    {U : E →L[ℝ] E} {δ q : ℝ} (h₁ : ‖U - ContinuousLinearMap.id ℝ E‖ ≤ δ)
    (h₂ : ‖U - (ContinuousLinearMap.id ℝ E + R j d h)‖ ≤ q) :
    ‖T j ξ p h U X - (X + H j d ξ p h X)‖ ≤
      q * ‖X‖ + δ * ((|ξ X| + |ξ (j X)|) * ‖h‖) := by
  let I := ContinuousLinearMap.id ℝ E
  have he : T j ξ p h U X - (X + H j d ξ p h X) =
      (U - (I + R j d h)) X + (U - I) (V j ξ p h X) := by
    simp only [I, H, T, comp_apply, add_apply, id_apply, sub_apply, map_add]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((U - (I + R j d h)).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  · exact ((U - I).le_opNorm _).trans (mul_le_mul h₁ (V_bound ho ξ hp h X)
      (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- A single transport works for all initial vectors and all Jacobi
variations simultaneously. The bound is stated before absorbing constants. -/
theorem paired_velocity [FiniteDimensional ℝ E]
    {J D DD A : ℝ → E →L[ℝ] E} {M K C r : ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt J (D t) (Icc 0 1) t)
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, J t (J t X) = -X)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X, ‖J t X‖ = ‖X‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt D (DD t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ M * r)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖DD t‖ ≤ K * r ^ 2)
    (hsmall : M * r ≤ 1)
    (hA : ContinuousOn A (Icc 0 1))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ C * r ^ 2) (hcurv : C * r ^ 2 ≤ 1/2)
    (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) {p : ℝ} (hp : 1 ≤ p)
    (h : E) (hinit : D 0 = d h) :
    ∃ U : E →L[ℝ] E, (∀ X, ‖U X‖ = ‖X‖) ∧
      (∀ X, J 1 (T (J 0) ξ p h U X) = T (J 0) ξ p h U (J 0 X)) ∧
      ∀ (X : E) (Y Y' : ℝ → E), Moving.IsJacobi A Y Y' → Y 0 = X →
        Y' 0 = H (J 0) d ξ p h X →
        ‖Y 1 - T (J 0) ξ p h U X‖ ≤
          2 * C * r ^ 2 * (‖X‖ + ‖H (J 0) d ξ p h X‖) +
          ((K / 2 + 3 * M ^ 2 / 4) * r ^ 2 * ‖X‖ +
           M * r / 2 * ((|ξ X| + |ξ (J 0 X)|) * ‖h‖)) := by
  obtain ⟨W, hW, h₁, h₂⟩ := unitary_endpoint hJ hj ho hD hb hc hsmall
  let U := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨U, W.norm_map, T_complex (hj 0 hz) ξ p h U hW, ?_⟩
  intro X Y Y' hY hX hY₀
  have hjac := (Moving.jacobi_estimates hA hY hC hcurv (right_mem_Icc.mpr zero_le_one)).1
  rw [hX, hY₀, one_smul, one_pow, mul_one] at hjac
  rw [hinit] at h₂
  have hv := velocity_remainder (ho 0 hz) d ξ hp h X h₁ h₂
  rw [norm_sub_rev] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hjac hv)

/-- Replacement in a symmetric real Hessian, with no positivity required. -/
theorem hessian_replacement (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ X Y, B X Y = B Y X) (Y Z : E) :
    |B Y Y - B Z Z| ≤ ‖B‖ * ‖Y - Z‖ * ‖Y + Z‖ := by
  have he : B Y Y - B Z Z = B (Y - Z) (Y + Z) := by
    rw [map_sub, sub_apply, map_add, map_add, hs Z Y]
    ring
  rw [he, ← Real.norm_eq_abs]
  exact ((B (Y - Z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))

end MAKH.Transport
