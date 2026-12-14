module

public import MAKH.Modulus

@[expose] public section

/-! Common upper modulus for the smooth data, MA §4.2.
No concavity, continuity away from the origin or doubling is required. -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace MAKH.Mollify

/-- The modulus in equation (approxmod). -/
def scaled (C : ℝ) (Ω : ℝ → ℝ) (r : ℝ) : ℝ := C * (Ω (C*r) + r)

variable {M : Type*} [PseudoMetricSpace M] {F G : M → ℝ} {C R : ℝ} {Ω : ℝ → ℝ}

private theorem scale_mem (hC : 1 ≤ C) {r : ℝ} (hr : r ∈ Icc 0 (R/C)) : C*r ∈ Icc 0 R := by
  have hp : 0 < C := by linarith
  exact ⟨mul_nonneg hp.le hr.1, (mul_le_mul_of_nonneg_left hr.2 hp.le).trans_eq
    (mul_div_cancel₀ _ hp.ne')⟩

private theorem scale_mono (hC : 1 ≤ C) (hm : MonotoneOn Ω (Icc 0 R)) :
    MonotoneOn (scaled C Ω) (Icc 0 (R/C)) := by
  have hc : 0 ≤ C := by linarith
  intro a ha b hb hab
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hm (scale_mem hC ha) (scale_mem hC hb) (mul_le_mul_of_nonneg_left hab hc)) hab) hc

private theorem scale_nn (hC : 1 ≤ C) (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    {r : ℝ} (hr : r ∈ Icc 0 (R/C)) : 0 ≤ scaled C Ω r :=
  mul_nonneg (by linarith) (add_nonneg (hn _ (scale_mem hC hr)) hr.1)

/-- The scaled bound really is a data modulus on the smaller interval. -/
theorem scaled_modulus (hC : 1 ≤ C) (hm : IsDataModulus F Ω R)
    (hG : ∀ x y, dist x y ≤ R/C → |G x - G y| ≤ scaled C Ω (dist x y)) :
    IsDataModulus G (scaled C Ω) (R/C) := by
  obtain ⟨hr,h1,hn,ho,hz,ht,_⟩ := hm
  have hc : 0 < C := by linarith
  refine ⟨div_pos hr hc, (div_le_self hr.le hC).trans h1, fun _ h => scale_nn hC hn h,
    scale_mono hC ho, by simp [scaled,hz], ?_, hG⟩
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmul : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht
  change Tendsto (fun x => C * (Ω (C*x) + x)) (𝓝[>] 0) (𝓝 0)
  simpa only [Function.comp_def, add_zero, mul_zero] using
    ((ht.comp hmul).add hi).const_mul C

private theorem dyadic {w : ℝ → ℝ} (hr : 0 < R) (hm : MonotoneOn w (Ioc 0 R))
    (hn : ∀ r ∈ Ioc 0 R, 0 ≤ w r) :
    IntegrableOn (fun t => w t / t) (Ioc 0 R) ↔ Summable (fun n : ℕ => w (R * (1/2)^n)) :=
  dini_iff_summable_geometric hr (by norm_num) (by norm_num) hm hn

/-- Ordinary Dini summability survives the change of scale and the partition error. -/
theorem scaled_dini (hC : 1 ≤ C) (hr : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ r ∈ Icc 0 R, 0 ≤ Ω r) (hi : DiniAt Ω R 1) :
    DiniAt (scaled C Ω) (R/C) 1 := by
  have hc : 0 < C := by linarith
  have hs := (dyadic hr (hm.mono Ioc_subset_Icc_self)
    (fun _ h => hn _ (Ioc_subset_Icc_self h))).mp (dini_one.mp hi)
  have hl := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)).mul_left (R/C)
  apply dini_one.mpr
  apply (dyadic (div_pos hr hc) ((scale_mono hC hm).mono Ioc_subset_Icc_self)
    (fun _ h => scale_nn hC hn (Ioc_subset_Icc_self h))).mpr
  apply ((hs.add hl).mul_left C).congr
  intro n
  simp only [scaled, ← mul_assoc C (R/C), mul_div_cancel₀ R hc.ne']

/-- Square-root Dini summability survives the same operation. -/
theorem scaled_root_dini (hC : 1 ≤ C) (hr : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ r ∈ Icc 0 R, 0 ≤ Ω r) (hi : DiniAt Ω R (1/2)) :
    DiniAt (scaled C Ω) (R/C) (1/2) := by
  have hc : 0 < C := by linarith
  obtain ⟨hmon,_,hint⟩ := (scale_inputs hr (hm.mono Ioc_subset_Icc_self)
    (fun _ h => hn _ (Ioc_subset_Icc_self h))).2 hi
  have hs := (dyadic hr hmon (fun _ _ => Real.sqrt_nonneg _)).mp hint
  apply dini_half.mpr
  apply (dyadic (w := fun t => √(scaled C Ω t)) (div_pos hr hc)
    (fun _ ha _ hb h => Real.sqrt_le_sqrt
      (scale_mono hC hm (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb) h))
    (fun _ _ => Real.sqrt_nonneg _)).mpr
  refine (hs.mul_left (√C)).of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) ?_
  intro n
  dsimp only [scaled]
  rw [Real.sqrt_mul hc.le, ← mul_assoc C (R/C), mul_div_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (div_le_self hr.le hC) (by positivity)))) (Real.sqrt_nonneg _)

/-- A power control on the original modulus leads to a bound with exactly
the same exponent, including at the endpoint exponent one. -/
theorem scaled_holder {α H : ℝ} (hC : 1 ≤ C) (hr : 0 < R) (h1 : R ≤ 1)
    (ha : 0 < α) (ha' : α ≤ 1)
    (hh : ∀ r ∈ Icc 0 R, Ω r ≤ H * r ^ α) :
    ∀ r ∈ Icc 0 (R/C), scaled C Ω r ≤ (C*(H*C^α + 1)) * r ^ α := by
  intro r ht
  have hc : 0 < C := by linarith
  have hrt : r ≤ r ^ α := by
    rcases ht.1.eq_or_lt with h|h
    · simp [← h,Real.zero_rpow ha.ne']
    simpa using Real.rpow_le_rpow_of_exponent_ge h
      (ht.2.trans ((div_le_self hr.le hC).trans h1)) ha'
  have h := hh _ (scale_mem hC ht)
  rw [Real.mul_rpow hc.le ht.1] at h
  exact (mul_le_mul_of_nonneg_left (add_le_add h hrt) hc.le).trans_eq (by ring)

end MAKH.Mollify
