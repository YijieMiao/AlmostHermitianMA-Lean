module

public import MAKH.AscoliApprox
public import MAKH.CTWLowerNormalize
public import MAKH.Mean

@[expose] public section
noncomputable section
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 680000


variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] {n : ℕ}
    {J : EndField E M} {ωg χ : TwoField E M} [MeasurableSpace M]
    {u v F : M → ℝ} {b c : ℝ}

/-- The original top-degree equation with the integral normalization.
The right-hand constant is kept explicit. -/
def MeanSolution (μ : Measure M) (n : ℕ) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (u F : M → ℝ) (b : ℝ) : Prop :=
  ContMDiff I₀ 𝓘(ℝ) 2 u ∧ (∫ x, u x ∂μ) = 0 ∧
  (∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X
    (inFrame J p (chartAt E p p) X)) ∧
  ∀ p, realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
      (potentialForm_skew u _ _ p (center_skew hw p)) ^ n =
    Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n

variable [CompactSpace M] [T2Space M] [OpensMeasurableSpace M]
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}

theorem solution_mean (μ : Measure M) [IsProbabilityMeasure μ]
    (h : solution n hw hχ u F b) :
    MeanSolution μ n hw hχ (fun x => u x - ∫ y, u y ∂μ) F b := by
  refine ⟨h.1.sub contMDiff_const,(zero_mean μ ⟨u,h.1.continuous⟩).1,?_,?_⟩
  · intro p
    rw [CTW.translate_form]
    exact h.2.2.1 p
  · intro p
    simpa only [CTW.translate_form] using h.2.2.2 p

variable [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]

theorem mean_unique (μ : Measure M) [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (h : MeanSolution μ n hw hχ u F b) (h' : MeanSolution μ n hw hχ v F c) :
    u = v ∧ b = c := by
  obtain ⟨d,_,hu⟩ := CTW.normalize_equation_two hd hJ hw hχ h.1 h.2.2.2
  obtain ⟨e,_,hv⟩ := CTW.normalize_equation_two hd hJ hw hχ h'.1 h'.2.2.2
  obtain ⟨he,he'⟩ := solution_unique hd hJ hw hχ hu hv
  have hi : Integrable u μ := by
    rw [← integrableOn_univ]
    exact h.1.continuous.continuousOn.integrableOn_compact isCompact_univ
  have hi' : Integrable v μ := by
    rw [← integrableOn_univ]
    exact h'.1.continuous.continuousOn.integrableOn_compact isCompact_univ
  have hn : (∫ x, u x - d ∂μ) = ∫ x, v x - e ∂μ := congrArg (fun f => ∫ x, f x ∂μ) he
  rw [integral_sub hi (integrable_const _),integral_sub hi' (integrable_const _),
    h.2.1,h'.2.1,integral_const,integral_const,probReal_univ,one_smul,one_smul] at hn
  have de : d = e := by linarith
  subst e
  exact ⟨funext fun x => sub_left_injective (congrFun he x),he'⟩

end MAKH.AH
