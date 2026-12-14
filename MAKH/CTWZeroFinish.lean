module

public import MAKH.AbpUpper
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Closing the C⁰ estimate using logarithmic oscillation

The two contacts may occur in different charts and use different
finite atlases. Their respective integrals interact through just one
real number, the common center of the logarithmic potential.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.AH Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

/-- The chord on the interval [1,1+d]. -/
theorem depth_chord {t d : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≤ d) :
    Real.log (1+d) * t ≤ d * Real.log (1+t) := by
  have ha : 0 ≤ t/d := div_nonneg ht hd.le
  have hb : 0 ≤ 1-t/d := sub_nonneg.mpr ((div_le_one hd).mpr ht')
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+d ∈ Ioi (0:ℝ) from by simp;linarith) (show (1:ℝ) ∈ Ioi 0 from one_pos)
    ha hb (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at h
  rw [show t/d*(1+d)+(1-t/d) = 1+t by field_simp;ring,div_mul_eq_mul_div,
    div_le_iff₀ hd] at h
  rwa [mul_comm _ t,mul_comm d]

section Scalar
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] {u : X → ℝ} {C A α L c : ℝ}

private theorem integrable_cont {g : X → ℝ} (hg : Continuous g) : Integrable g ν :=
  memLp_one_iff_integrable.mp (ContinuousMap.memLp ν ℝ (⟨g,hg⟩ : C(X,ℝ)))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem cont_log_sub (hu : Continuous u) (hn : ∀ y, u y ≤ 0) :
    Continuous (fun x ↦ Real.log (1-u x)) :=
  (continuous_const.sub hu).log (fun x ↦ (sub_pos.mpr ((hn x).trans_lt one_pos)).ne')

/-- The mass of the region near the maximum fixes an upper bound
on the logarithmic center. -/
theorem center_bound (hu : Continuous u) (hn : ∀ y, u y ≤ 0)
    (hα : 0 < α) (hC : 0 < C) (hm : α ≤ ν.real {y | |u y| ≤ A})
    (hi : (∫ x, |Real.log (1-u x)-c| ∂ν) ≤ C) : c ≤ A + C/α := by
  by_cases h : c ≤ A
  · exact h.trans (le_add_of_nonneg_right (div_pos hC hα).le)
  let S := {y | |u y| ≤ A}
  have hS : MeasurableSet S := (isClosed_le hu.abs continuous_const).measurableSet
  have hg := integrable_cont ν (((cont_log_sub hu hn).sub (continuous_const (y := c))).abs)
  have hb : (∫ _ in S, c-A ∂ν) ≤ ∫ y in S, |Real.log (1-u y)-c| ∂ν := by
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν S)) hg.integrableOn hS ?_
    intro x hx
    have hx' : |u x| ≤ A := hx
    have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr ((hn x).trans_lt one_pos))
    linarith only [hl,(abs_le.mp hx').1,neg_le_abs (Real.log (1-u x)-c)]
  rw [setIntegral_const,smul_eq_mul] at hb
  have h₁ := (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge h))).trans
    (hb.trans ((integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ ↦ abs_nonneg _) hg).trans hi))
  rw [mul_comm,← le_div_iff₀ hα] at h₁
  linarith

/-- An estimate at a second measure, with the same center. -/
theorem logarithm_integral (hu : Continuous u) (hn : ∀ y, u y ≤ 0) (hc : c ≤ L)
    (hi : (∫ x, |Real.log (1-u x)-c| ∂ν) ≤ C) :
    (∫ x, Real.log (1-u x) ∂ν) ≤ C + ν.real univ * L := by
  have hg := integrable_cont ν (((cont_log_sub hu hn).sub (continuous_const (y := c))).abs)
  have h := integral_mono (integrable_cont ν (cont_log_sub hu hn)) (hg.add (integrable_const L))
    (fun x ↦ by
      simp only [Pi.add_apply,Pi.sub_apply]
      linarith only [hc,le_abs_self (Real.log (1-u x)-c)])
  simp only [Pi.add_apply] at h
  rw [integral_add hg (integrable_const L),integral_const,smul_eq_mul] at h
  exact h.trans (add_le_add hi le_rfl)

theorem depth_of_logarithm (φ : C(X,ℝ)) (hn : ∀ y, φ y ≤ 0)
    (hd : 0 < ‖φ‖) {D : ℝ} (hD : 0 < D)
    (habp : ‖φ‖ ≤ D * ∫ y, |φ y| ∂ν)
    (hi : (∫ x, Real.log (1-φ x) ∂ν) ≤ L) : ‖φ‖ ≤ Real.exp (D*L) := by
  have h := integral_mono ((integrable_cont ν φ.continuous.abs).const_mul (Real.log (1+‖φ‖)))
    ((integrable_cont ν (cont_log_sub φ.continuous hn)).const_mul ‖φ‖) (fun x ↦ by
      have hl : |φ x| ≤ ‖φ‖ := by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x
      have he := depth_chord hd (abs_nonneg _) hl
      simpa only [abs_of_nonpos (hn x),← sub_eq_add_neg] using he)
  rw [integral_const_mul,integral_const_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left habp
    (Real.log_nonneg (le_add_of_nonneg_right hd.le))
  rw [mul_left_comm _ D] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hi hd.le)) hD.le)
  rw [mul_comm _ ‖φ‖,mul_left_comm D, mul_le_mul_iff_right₀ hd] at h₂
  exact (le_add_of_nonneg_left zero_le_one).trans
    ((Real.log_le_iff_le_exp (by positivity)).mp h₂)

end Scalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- The two-contact argument. Each atlas may have its own oscillation bound. -/
theorem c0_of_log_center (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hlog : ∃ c : (M → ℝ) → ℝ, ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∫ x, |Real.log (1-u x)-c u| ∂atlasMeasure μ W) ≤ C)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 := by
  obtain ⟨V,A,α,_,hα,hV,hm⟩ := upper_contact_region μ hd hJ hw hχ
  obtain ⟨W,B,D,hB,hD,hW,_,hdepth⟩ := depth_to_integral μ hd hJ hw hχ K
  obtain ⟨c,h⟩ := hlog
  obtain ⟨C,hC,hc⟩ := h V hV
  obtain ⟨L,_,hl⟩ := h W hW
  have h₁ := atlasMeasure_finite μ V
  have h₂ := atlasMeasure_finite μ W
  let T := L + (atlasMeasure μ W).real univ * (A + C/α)
  refine ⟨max B (Real.exp (D*T)),lt_max_of_lt_left hB,?_⟩
  intro φ F b hφ hF y
  let u : C(M,ℝ) := ⟨φ,hφ.1.continuous⟩
  have hn (x) : φ x ≤ 0 :=
    (le_csSup (isCompact_range hφ.1.continuous).bddAbove (mem_range_self x)).trans_eq hφ.2.1
  refine ⟨?_,hn y⟩
  have hu : |φ y| ≤ ‖u‖ := by rw [←Real.norm_eq_abs]; exact u.norm_coe_le_norm y
  refine (abs_le.mp (hu.trans ?_)).1
  rcases le_total ‖u‖ B with h|h
  · exact h.trans (le_max_left _ _)
  have hs := center_bound (atlasMeasure μ V) hφ.1.continuous hn hα hC (hm φ F b hφ) (hc φ F b hφ)
  have hi := logarithm_integral (atlasMeasure μ W) hφ.1.continuous hn hs (hl φ F b hφ)
  exact (depth_of_logarithm (atlasMeasure μ W) u hn (hB.trans_le h) hD
    (hdepth u F b hφ hF h) hi).trans (le_max_right _ _)

end MAKH.Abp
