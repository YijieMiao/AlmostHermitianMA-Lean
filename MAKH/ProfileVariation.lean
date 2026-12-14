module

public import MAKH.ProfileCost
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# The one-sided first variation of the maximizing functional

The univariate cost WmΨ is kept as a single function A. At the maximizing
profile, q = 2A'(P(h)). The variation is tested on segments, without
assuming the pointwise constraint is inactive.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Real

namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h Z : α → E} {z : α → ℝ} {σ q B ρ : ℝ}

omit [CompleteSpace E] in
private theorem cross_integrable (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun x => ⟪h x, Z x⟫_ℝ) μ := by
  apply (hh.norm.integrable_mul hZ.norm).mono'
    (hh.aestronglyMeasurable.inner (𝕜 := ℝ) hZ.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _

omit [CompleteSpace E] in
private theorem moment_integrable' (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => z x • h x) μ := by
  apply (hz.norm.integrable_mul hh.norm).mono'
    (hz.aestronglyMeasurable.smul hh.aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_smul (z x) (h x)).le

omit [CompleteSpace E] in
private theorem coeff_line (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ) (t : ℝ) :
    coeff μ z (fun x => h x + t • Z x) = coeff μ z h + t • coeff μ z Z := by
  unfold coeff
  simp_rw [smul_add, smul_comm (z _) t]
  have hi : Integrable (fun x => t • (z x • Z x)) μ := (moment_integrable' hz hZ).smul t
  rw [integral_add (moment_integrable' hz hh) hi, integral_smul, smul_add, smul_comm _ t]

omit [CompleteSpace E] in
private theorem norm_integral_deriv (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖h x + t • Z x‖ ^ 2 ∂μ)
      (2 * ∫ x, ⟪h x, Z x⟫_ℝ ∂μ) 0 := by
  have he (t : ℝ) : (∫ x, ‖h x + t • Z x‖ ^ 2 ∂μ) =
      (∫ x, ‖h x‖ ^ 2 ∂μ) + 2 * (t * ∫ x, ⟪h x, Z x⟫_ℝ ∂μ) +
        t ^ 2 * ∫ x, ‖Z x‖ ^ 2 ∂μ := by
    have ht := ((cross_integrable hh hZ).const_mul t).const_mul 2
    have hi : Integrable (fun x => ‖h x‖ ^ 2 + 2 * (t * ⟪h x, Z x⟫_ℝ)) μ :=
      hh.norm.integrable_sq.add ht
    simp_rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    rw [integral_add hi (hZ.norm.integrable_sq.const_mul _),
      integral_add hh.norm.integrable_sq ht, integral_const_mul, integral_const_mul,
      integral_const_mul]
  simp_rw [he]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using ((((ht.mul_const (∫ x, ⟪h x, Z x⟫_ℝ ∂μ)).const_mul 2).const_add
    (∫ x, ‖h x‖ ^ 2 ∂μ)).fun_add ((ht.fun_pow 2).mul_const (∫ x, ‖Z x‖ ^ 2 ∂μ)))

omit [CompleteSpace E] in
private theorem line_deriv (u v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => u + t • v) v s := by
  simpa using (((hasDerivAt_id' s).smul_const v).const_add u)

omit [CompleteSpace E] in
private theorem pairing_integrable (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ)
    (B : ℝ) : Integrable (fun x =>
      ⟪(1+B) • h x - B • (z x • coeff μ z h), Z x⟫_ℝ) μ := by
  have hm := moment_integrable' hz hZ
  have ht := (hm.const_inner (𝕜 := ℝ) (coeff μ z h)).const_mul B
  simp_rw [inner_sub_left, real_inner_smul_left]
  simpa only [real_inner_smul_right] using!
    (((cross_integrable hh hZ).const_mul (1+B)).sub ht)

/-- Differentiate the original penalized cost along every L² direction. -/
theorem cost_deriv (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    HasDerivAt (fun t : ℝ => cost μ z B (fun x => h x + t • Z x))
      (2 * ∫ x, ⟪(1+B) • h x - B • (z x • coeff μ z h), Z x⟫_ℝ ∂μ) 0 := by
  let a := coeff μ z h
  let b := coeff μ z Z
  have hline (t : ℝ) : MemLp (fun x => h x + t • Z x) 2 μ := hh.add (hZ.const_smul t)
  have he (t : ℝ) := (cost_identity hz (hline t) hσ hs B).1
  simp_rw [he, coeff_line hz hh hZ]
  have hm := moment_integrable' hz hZ
  have hpair : (∫ x, ⟪(1+B) • h x - B • (z x • a), Z x⟫_ℝ ∂μ) =
      (1+B) * (∫ x, ⟪h x, Z x⟫_ℝ ∂μ) - B * (σ ^ 2 * ⟪a, b⟫_ℝ) := by
    have hp (x) : ⟪(1+B) • h x - B • (z x • a), Z x⟫_ℝ =
        (1+B) * ⟪h x, Z x⟫_ℝ - B * ⟪a, z x • Z x⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    simp_rw [hp]
    rw [integral_sub ((cross_integrable hh hZ).const_mul _) ((hm.const_inner a).const_mul _),
      integral_const_mul, integral_const_mul, integral_inner hm, coeff_moment hσ hs,
      real_inner_smul_right]
  rw [hpair]
  have hd := ((norm_integral_deriv hh hZ).const_mul (1+B)).fun_sub
    ((line_deriv a b 0).norm_sq.const_mul (B * σ ^ 2))
  simp only [zero_smul, add_zero] at hd
  convert hd using 1
  ring

variable [IsProbabilityMeasure μ] {U : E → ℝ} {G : E → E} {A : ℝ → ℝ} {M : ℝ}

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private theorem integrand_deriv (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hM : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M)
    (hh : Integrable h μ) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hi : Integrable (fun x => U (h x)) μ)
    (hZ : Integrable Z μ) (hZb : ∀ᵐ x ∂μ, ‖Z x‖ ≤ 2 * ρ) :
    Integrable (fun x => ⟪G (h x), Z x⟫_ℝ) μ ∧
      HasDerivAt (fun t : ℝ => ∫ x, U (h x + t • Z x) ∂μ)
        (∫ x, ⟪G (h x), Z x⟫_ℝ ∂μ) 0 := by
  let F := fun (t : ℝ) (x : α) => U (h x + t • Z x)
  let F' := fun (t : ℝ) (x : α) => ⟪G (h x + t • Z x), Z x⟫_ℝ
  have hline (t : ℝ) : AEStronglyMeasurable (fun x => h x + t • Z x) μ :=
    (hh.add (hZ.smul t)).aestronglyMeasurable
  have hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t => hU.comp_aestronglyMeasurable (hline t)
  have hi' : Integrable (F 0) μ := by simpa [F]
  have hm : AEStronglyMeasurable (F' 0) μ :=
    (hG.comp_aestronglyMeasurable (hline 0)).inner (𝕜 := ℝ) hZ.aestronglyMeasurable
  let I := Icc (-1 / 2 : ℝ) (1 / 2)
  have hI : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hs : ∀ᵐ x ∂μ, ∀ t ∈ I, ‖h x + t • Z x‖ ≤ 2 * ρ := by
    filter_upwards [hb, hZb] with x hx hx'
    intro t ht
    have ht' : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [hx, hx', mul_le_mul_of_nonneg_right ht' (norm_nonneg (Z x))]
  have hdom : ∀ᵐ x ∂μ, ∀ t ∈ I, ‖F' t x‖ ≤ M * ‖Z x‖ := by
    filter_upwards [hs] with x hx
    intro t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (hx t ht)) (norm_nonneg _))
  have hder : ∀ᵐ x ∂μ, ∀ t ∈ I, HasDerivAt (fun s => F s x) (F' t x) t := by
    filter_upwards [hs] with x hx
    intro t ht
    exact (hDU _ (hx t ht)).comp_hasDerivAt t (line_deriv (h x) (Z x) t)
  simpa only [F, F', zero_smul, add_zero] using
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hI hmeas hi' hm hdom
      (hZ.norm.const_mul M) hder

private theorem nonpos_at_zero {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt f v 0)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ f 0) : v ≤ 0 := by
  have hloc : IsLocalMaxOn f (Icc 0 1) 0 := (show IsMaxOn f (Icc 0 1) 0 from
    fun t ht => hm t ht).isLocalMaxOn
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
  simpa using hloc.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hy

/-- A constrained maximum implies the one-sided variational inequality.
The derivative bound is required only on the doubled tangent ball. -/
theorem stationary_of_max (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hM : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M)
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hi : Integrable (fun x => U (h x)) μ)
    (hA : HasDerivAt A (q / 2) (cost μ z B h))
    (hmax : ∀ u : α → E, Integrable u μ → (∫ x, u x ∂μ) = 0 →
      (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) → (∫ x, U (u x) ∂μ) - A (cost μ z B u) ≤
        (∫ x, U (h x) ∂μ) - A (cost μ z B h)) :
    Stationary μ ρ h (fun x => residual G q B (coeff μ z h) (z x) (h x)) := by
  intro Z hZ hZm hZe
  have hZb : ∀ᵐ x ∂μ, ‖Z x‖ ≤ 2 * ρ := by
    filter_upwards [hb, hZe] with x hx hx'
    have he := norm_sub_le (h x + Z x) (h x)
    rw [add_sub_cancel_left] at he
    linarith
  have h₂ : MemLp h 2 μ := MemLp.of_bound hh.aestronglyMeasurable _ hb
  have hZ₂ : MemLp Z 2 μ := MemLp.of_bound hZ.aestronglyMeasurable _ hZb
  let u := fun (t : ℝ) (x : α) => h x + t • Z x
  have hu : u 0 = h := by ext x; simp [u]
  have hstep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂μ, ‖u t x‖ ≤ ρ := by
    filter_upwards [hb, hZe] with x hx hx'
    have he : u t x = (1-t) • h x + t • (h x + Z x) := by
      unfold u
      rw [sub_smul, one_smul, smul_add]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    have ht' := sub_nonneg.mpr ht.2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht.1, abs_of_nonneg ht']
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ht')
      (mul_le_mul_of_nonneg_left hx' ht.1)).trans_eq (by ring)
  have hfun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ x, U (u t x) ∂μ) - A (cost μ z B (u t)) ≤
        (∫ x, U (u 0 x) ∂μ) - A (cost μ z B (u 0)) := by
    rw [hu]
    have hit : Integrable (fun x => t • Z x) μ := hZ.smul t
    apply hmax _ (hh.add hit) _ (hstep t ht)
    change (∫ x, h x + t • Z x ∂μ) = 0
    rw [integral_add hh hit, integral_smul, hm, hZm, smul_zero, add_zero]
  obtain ⟨hgi, hd⟩ := integrand_deriv hU hG hDU hM hh hb hi hZ hZb
  have hA' : HasDerivAt A (q / 2) (cost μ z B (u 0)) := by rwa [hu]
  have dc := hA'.comp 0 (cost_deriv hz h₂ hZ₂ hσ hs B)
  have hle := nonpos_at_zero (hd.fun_sub dc) hfun
  simp_rw [residual, inner_sub_left, real_inner_smul_left]
  have hp := pairing_integrable hz h₂ hZ₂ B
  rw [integral_sub hgi (hp.const_mul q), integral_const_mul]
  linarith only [hle]

/-- From the maximum of the numerator minus the scaled cost to the Euler
equation and radial identity. Here A(P) = m W Ψ(P), D = L P(h), and the
fixed gradient Lipschitz constant K may be taken to be 3 C_* L. -/
theorem max_to_euler_and_radial {p L K : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ p * L * (1 + B))
    (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hM : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hi : Integrable (fun x => U (h x)) μ)
    (hsmall : 2 * √(cost μ z B h) / σ ≤ ρ / 2)
    (hA : HasDerivAt A (p * L / 2) (cost μ z B h))
    (hmax : ∀ u : α → E, Integrable u μ → (∫ x, u x ∂μ) = 0 →
      (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) → (∫ x, U (u x) ∂μ) - A (cost μ z B u) ≤
        (∫ x, U (h x) ∂μ) - A (cost μ z B h)) :
    let a := coeff μ z h
    let P := cost μ z B h
    (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ 2 * B / (1 + B) * ‖a‖ * |z x - z y|) ∧
    (∀ᵐ x ∂μ, ‖h x‖ ≤ 2 * √P / σ) ∧
    (∃ ℓ : E, ∀ᵐ x ∂μ, G (h x) = ℓ + (p*L) • ((1+B) • h x - B • (z x • a))) ∧
    (∫ x, ⟪G (h x), h x⟫_ℝ ∂μ) = p * (L * P) := by
  intro a P
  have hz₂ : MemLp z 2 μ := MemLp.of_bound hz.aestronglyMeasurable 1
    (by simpa only [Real.norm_eq_abs] using hzb)
  have hh₂ : MemLp h 2 μ := MemLp.of_bound hh.aestronglyMeasurable _ hb
  have ha := (cost_bounds hz₂ hh₂ hσ hs hB).2.2
  have hq := mul_pos hp hL
  have hv := stationary_of_max hU hG hDU hM hz₂ hσ hs hh hm hb hi hA hmax
  have hiG : Integrable (fun x => G (h x)) μ := by
    apply (integrable_const M).mono' (hG.comp_aestronglyMeasurable hh.aestronglyMeasurable)
    filter_upwards [hb] with x hx
    exact hM _ (by linarith)
  have hiR : Integrable (fun x => residual G (p*L) B a (z x) (h x)) μ :=
    hiG.sub (((hh.smul (1+B)).sub ((hz.smul_const a).smul B)).smul (p*L))
  obtain ⟨ℓ, he⟩ := euler_ae hρ hq hB hK hgap hg hz hzm hzb hh hm hb hiR hv hσ ha hsmall
  exact ⟨exchange_lipschitz hq hB hgap hg hh hb hiR hv,
    profile_bound hq hB hgap hg hz hzm hzb hh hm hb hiR hv hσ ha, ⟨ℓ, he⟩,
    (radial_identity hz₂ hh₂ hm hσ hs he).trans (mul_assoc _ _ _)⟩

end MAKH.Profile
