module

public import MAKH.ProfileLaw
public import MAKH.ProfileCost
public import MAKH.Variance
public import MAKH.IntrinsicVariation

@[expose] public section

/-!
# Polarization of the displacement cost on the actual interval

MA §§3.1–3.3. We work with continuous representatives on [-1,1].
No condition is imposed beyond this interval. All integrals are against
the probability measure dz/2 from `Profile.intervalLaw`.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

/-- Closed parameter interval of the maximizing displacement. -/
def segment : Set ℝ := Icc (-1 : ℝ) 1

theorem ae_segment : ∀ᵐ z ∂intervalLaw, z ∈ segment :=
  intervalLaw_bound.mono fun _ h => abs_le.mp h

theorem law_int {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f segment) : Integrable f intervalLaw :=
  (hf.integrableOn_Icc (μ := volume)).smul_measure (by simp)

theorem law_mem {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f segment) : MemLp f 2 intervalLaw :=
  (memLp_two_iff_integrable_sq_norm (law_int hf).aestronglyMeasurable).mpr
    (law_int (hf.norm.pow 2))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h H Z : ℝ → E} {B r : ℝ}

/-- The profile plus a scalar multiple of a variation. -/
def shift (h H : ℝ → E) (s z : ℝ) : E := h z + s • H z

omit [CompleteSpace E] in
theorem cont_shift (hh : ContinuousOn h segment) (hH : ContinuousOn H segment) (s : ℝ) :
    ContinuousOn (shift h H s) segment := hh.add (continuousOn_const.smul hH)

omit [CompleteSpace E] in
theorem coeff_shift (hh : ContinuousOn h segment) (hH : ContinuousOn H segment) (s : ℝ) :
    coeff intervalLaw id (shift h H s) =
      coeff intervalLaw id h + s • coeff intervalLaw id H := by
  have eq : (fun z => id z • shift h H s z) =
      (fun z => id z • h z + s • id z • H z) := by
    ext z
    simp only [shift, smul_add, smul_comm (id z) s]
  unfold coeff
  have h₁ : Integrable (fun z => id z • h z) intervalLaw :=
    law_int (continuousOn_id.smul hh)
  have h₂ : Integrable (fun z => id z • H z) intervalLaw :=
    law_int (continuousOn_id.smul hH)
  have h₃ : Integrable (fun z => s • id z • H z) intervalLaw := h₂.smul s
  rw [eq, integral_add h₁ h₃, integral_smul, smul_add, smul_comm _ s]

/-- Polar form of P, expressed using the projection coefficient. -/
def pair (B : ℝ) (h H : ℝ → E) : ℝ :=
  (1+B) * (∫ z, ⟪h z,H z⟫ ∂intervalLaw) -
    B * (1/3) * ⟪coeff intervalLaw id h, coeff intervalLaw id H⟫

theorem pair_self (hh : ContinuousOn h segment) (B : ℝ) :
    pair B h h = cost intervalLaw id B h := by
  have hσ : (∫ x, (id x : ℝ) ^ 2 ∂intervalLaw) = √(1/3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    exact intervalLaw_second
  have he := (cost_identity intervalLaw_memLp (law_mem hh) (by positivity) hσ B).1
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)] at he
  simp only [pair, real_inner_self_eq_norm_sq]
  exact he.symm

theorem cost_upper (hh : ContinuousOn h segment) (hB : 0 ≤ B) :
    0 ≤ cost intervalLaw id B h ∧
      cost intervalLaw id B h ≤ (1+B) * ∫ z, ‖h z‖ ^ 2 ∂intervalLaw := by
  have hσ : (∫ x, (id x : ℝ) ^ 2 ∂intervalLaw) = √(1/3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    exact intervalLaw_second
  obtain ⟨ha,hb,_⟩ := cost_bounds intervalLaw_memLp (law_mem hh) (by positivity) hσ hB
  exact ⟨(integral_nonneg fun _ => sq_nonneg _).trans ha,hb⟩

omit [CompleteSpace E] in
theorem pair_symm (B : ℝ) (h H : ℝ → E) : pair B h H = pair B H h := by
  unfold pair
  rw [real_inner_comm (coeff intervalLaw id H)]
  simp_rw [fun z => real_inner_comm (H z) (h z)]

omit [CompleteSpace E] in
theorem pair_shift (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (hZ : ContinuousOn Z segment) (B s : ℝ) :
    pair B h (shift H Z s) = pair B h H + s * pair B h Z := by
  have h₁ := law_int (hh.inner (𝕜 := ℝ) hH)
  have h₂ := law_int (hh.inner (𝕜 := ℝ) hZ)
  rw [pair, coeff_shift hH hZ, pair, pair]
  simp only [shift, inner_add_right, real_inner_smul_right]
  rw [integral_add h₁ (h₂.const_mul s), integral_const_mul]
  ring

theorem cost_shift (hh : ContinuousOn h segment) (hH : ContinuousOn H segment)
    (B s : ℝ) :
    cost intervalLaw id B (shift h H s) = cost intervalLaw id B h +
      2 * s * pair B h H + s ^ 2 * cost intervalLaw id B H := by
  rw [← pair_self (cont_shift hh hH s), pair_shift (cont_shift hh hH s) hh hH,
    pair_symm B _ h, pair_symm B (shift _ _ _) H, pair_shift hh hh hH, pair_shift hH hh hH,
    pair_symm B H h, pair_self hh, pair_self hH]
  ring

theorem pair_sq_le (hh : ContinuousOn h segment) (hH : ContinuousOn H segment) (hB : 0 ≤ B) :
    pair B h H ^ 2 ≤ cost intervalLaw id B h * cost intervalLaw id B H := by
  apply mixed_variation_sq_le
  intro s
  rw [← cost_shift hh hH]
  exact (cost_upper (cont_shift hh hH s) hB).1


/-- Projection onto linear profiles commutes with each fixed linear map. -/
theorem coeff_map (hh : ContinuousOn h segment) (A : E →L[ℝ] E) :
    coeff intervalLaw id (fun z => A (h z)) = A (coeff intervalLaw id h) := by
  have h₁ : Integrable (fun z => id z • h z) intervalLaw :=
    law_int (continuousOn_id.smul hh)
  rw [coeff, coeff, map_smul, ← A.integral_comp_comm h₁]
  simp only [map_smul]

theorem pair_map (hh : ContinuousOn h segment) (A : E →L[ℝ] E) {u : ℝ}
    (ha : ∀ x, ⟪x,A x⟫ = u * ‖x‖ ^ 2) (B : ℝ) :
    pair B h (fun z => A (h z)) = u * cost intervalLaw id B h := by
  rw [← pair_self hh, pair, pair, coeff_map hh]
  simp only [ha, real_inner_self_eq_norm_sq]
  rw [integral_const_mul]
  ring

theorem cost_map (hh : ContinuousOn h segment) (A : E →L[ℝ] E) {u : ℝ}
    (ha : ∀ x, ‖A x‖ ^ 2 = u * ‖x‖ ^ 2) (B : ℝ) :
    cost intervalLaw id B (fun z => A (h z)) = u * cost intervalLaw id B h := by
  have hc : ContinuousOn (fun z => A (h z)) segment :=
    A.continuous.comp_continuousOn hh
  rw [← pair_self hh, ← pair_self hc, pair, pair, coeff_map hh]
  simp only [real_inner_self_eq_norm_sq, ha]
  rw [integral_const_mul]
  ring

/-- MA lines 1327–1341. For the designated variation, the cross product
and squared length are computed from the actual penalized integral. -/
theorem scale_variation (hh : ContinuousOn h segment)
    {J : E →L[ℝ] E} (ho : ∀ x, ‖J x‖ = ‖x‖) (hs : ∀ x, ⟪x,J x⟫ = 0)
    (ξ : E →L[ℝ] ℝ) (p B : ℝ) (X : E) :
    let V := fun z => Transport.V J ξ p (h z) X
    pair B h V = (-ξ X / p) * cost intervalLaw id B h ∧
    cost intervalLaw id B V = ((ξ X ^ 2 + ξ (J X) ^ 2) / p ^ 2) *
      cost intervalLaw id B h := by
  let A := (Transport.V J ξ p).flip X
  have ha (x : E) : A x = (-p⁻¹) • (ξ X • x - ξ (J X) • J x) := rfl
  constructor
  · apply pair_map hh A
    intro x
    rw [ha, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      hs, real_inner_self_eq_norm_sq]
    ring
  · apply cost_map hh A
    intro x
    rw [ha, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
      real_inner_smul_left, inner_smul_right, hs, norm_smul, norm_smul, ho,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring

end MAKH.Paired
