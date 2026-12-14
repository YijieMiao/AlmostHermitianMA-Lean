module

public import MAKH.SectionTwoCompact
public import MAKH.SectionTwoDensity

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

open MAKH.Strong

/-- The density with respect to the original top power, determined
uniquely as an exterior-form quotient. The smooth logarithm of the
background quotient is chosen before the data and the solution. -/
theorem solution_density (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G ∧
      (∀ p, realWedge (atCenter χ p) (center_skew hχ p) ^ n =
        Real.exp (G p) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
      ∀ {φ F : M → ℝ} {b : ℝ}, solution n hw hχ φ F b →
      ∃ f : M → ℝ, (∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
        (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
        f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
        (∀ p, 0 < f p ∧ f p = Real.exp (F p+b) * Real.exp (G p) ∧
          Real.log (f p) = F p+b+G p) ∧
        (∀ g : M → ℝ, (∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
          g p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) → g = f) := by
  obtain ⟨G,hG⟩ := (background_ratio hd hj hχ hw).exists
  refine ⟨G,background_ratio_smooth hd hj hχ hw hG,hG,?_⟩
  intro φ F b hs
  let f : M → ℝ := fun p => Real.exp (F p+b+G p)
  have he (p : M) : realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
    rw [hs.2.2.2 p,hG p,smul_smul,← Real.exp_add]
  refine ⟨f,he,fun p => ⟨Real.exp_pos _,Real.exp_add _ _,Real.log_exp _⟩,?_⟩
  intro g h
  funext p
  have hne := realWedge_power_ne_zero hd _ (frame_square hj p (mem_extChartAt_target p))
    _ (center_skew hw p) (center_type hw p) (center_positive hw p)
  exact smul_left_injective ℝ hne ((h p).symm.trans (he p))

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- The factorial disappears after normalization. -/
theorem volumeLaw_rescale (n : ℕ) (f : M → ℝ) :
    (∫ x, f x ∂dV) = (dV).real univ * ∫ x, f x ∂volumeLaw (E:=E) n := by
  rw [volumeLaw_integral,totalVolume_eq,topVolume,integral_smul_measure,
    ENNReal.toReal_natCast,smul_eq_mul]
  have h : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hv : 0 < (dV).real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos dV univ_nonempty).ne' (measure_lt_top _ _).ne
  field_simp

variable [ConnectedSpace M]

omit [Nonempty M] in
/-- The same estimate with the probability volume of MA §1. -/
theorem estimate_2_3_normalized (hd : finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂volumeLaw (E:=E) n := by
  obtain ⟨C,hC,h⟩ := estimate_2_3_riemannian hd hj hw hχ K
  have hv : 0 < (dV).real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos dV univ_nonempty).ne' (measure_lt_top _ _).ne
  refine ⟨C * (dV).real univ,mul_pos hC hv,?_⟩
  intro φ v F G b c hφ hv' hF hG
  rw [mul_assoc,← volumeLaw_rescale]
  exact h _ _ _ _ _ _ hφ hv' hF hG

end MAKH.Abp
