module

public import MAKH.AbpCompact
public import MAKH.CTWZeroGlobal
public import MAKH.AbpSquared

@[expose] public section

/-!
# MA Lemma 2.1 and the relative inequality (2.3)

One modulus is chosen before both the potential and its data. No
auxiliary measure or analytic estimate occurs in the lemma statement.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.AH Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- MA §2.2, pp. 5–6. This holds for any fixed metric inducing the manifold
topology. The smooth potentials of the manuscript need only be C². -/
theorem lemma_2_1 (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨C,hC,h⟩ := c0_uniform μ hd hJ hw hχ K
  refine modulus_of_c0 μ hd hJ hw hχ K C hC.le fun φ F b hφ hF y ↦ ?_
  exact abs_le.mpr ⟨(h _ _ _ hφ hF y).1,(h _ _ _ hφ hF y).2.trans hC.le⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M] {ν : Measure M} [IsFiniteMeasure ν]

/-- MA (2.3). The volume may be any fixed finite measure with positive
continuous local densities. No lower bound on either potential is needed. -/
theorem estimate_2_3 (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂ν := by
  obtain ⟨K₀,hK,h⟩ := c0_uniform μ hd hJ hw hχ K
  obtain ⟨C,hC,hc⟩ := relative_abp_volume μ hd hJ hw hχ hν K K₀ hK.le
  refine ⟨C,hC,fun φ v F G b c hφ hv hF hG ↦ ?_⟩
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (φ-v).continuous.norm.continuousOn
  have he : ‖φ y - v y‖ = ‖φ-v‖ := le_antisymm ((φ-v).norm_coe_le_norm y)
    (((φ-v).norm_le (norm_nonneg _)).mpr (fun x ↦ hy (mem_univ x)))
  rw [← he,Real.norm_eq_abs]
  exact hc φ v F G b c hφ hv hF hG (fun x ↦ (h _ _ _ hφ hF x).1)
    (fun x ↦ (h _ _ _ hv hG x).1) y

end MAKH.Abp
