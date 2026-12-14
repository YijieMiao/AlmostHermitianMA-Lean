module

public import MAKH.CTWNormalizeSmooth
public import MAKH.CTWChangeMetric
public import MAKH.CTWNonhom

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace

namespace MAKH.CTW
open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

/-- The smooth inhomogeneous equation up to one additive constant,
at any smooth positive form. No prescribed background compatibility
or measure is required. -/
theorem nonhom (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ (v : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw v (fun p ↦ y p + c) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine with_positive_metric hJ hw ?_
  intro g hc hs hw' hg
  exact nonhom_of_metric hd hJ hw' hg y hy

variable [MeasurableSpace M] [BorelSpace M]

/-- The invariant probability is unique. Smooth test data suffice to
determine the measure by smooth approximation on the compact manifold. -/
theorem unique_invariant (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) :
    ∃! μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0 := by
  obtain ⟨μ,hμ,h⟩ := exists_invariant hd hJ hw
  refine ⟨μ,⟨hμ,h⟩,?_⟩
  rintro ν ⟨hν,h'⟩
  apply eq_of_smooth_integrals (E:=E)
  intro f
  let y : C(M,ℝ) := ⟨f,f.contMDiff.continuous⟩
  obtain ⟨v,c,hv⟩ := nonhom hd hJ hw y f.contMDiff
  exact neg_injective ((offset_of_invariance h' v y hv).symm.trans
    (offset_of_invariance h v y hv))

/-- Sharp solvability criterion for smooth right hand sides. The invariant
law determines the correction constant. The normalization law ν can be
chosen independently of that invariant law. -/
theorem smooth_nonhom (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      (∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0) ∧
      ∀ (ν : Measure M) [IsProbabilityMeasure ν] (y : C(M,ℝ)), ContMDiff I₀ 𝓘(ℝ) ∞ y →
        (∃! z : C^∞⟮I₀,M; ℝ⟯ × ℝ,
          Canonical n hw z.1 (fun p ↦ y p + z.2) ∧ (∫ p, z.1 p ∂ν) = 0) ∧
        (∀ (u : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw u (fun p ↦ y p + c) →
          c = -(∫ p, y p ∂μ)) ∧
        ((∃! u : C^∞⟮I₀,M; ℝ⟯, Canonical n hw u y ∧ (∫ p, u p ∂ν) = 0) ↔
          (∫ p, y p ∂μ) = 0) := by
  obtain ⟨μ,hμ,hinv⟩ := (unique_invariant hd hJ hw).exists
  refine ⟨μ,hμ,hinv,?_⟩
  intro ν hν y hy
  obtain ⟨v,c,hv⟩ := nonhom hd hJ hw y hy
  have hmean := offset_of_invariance hinv v y hv
  obtain ⟨u,hu,hunique⟩ := normalize_smooth hd hJ hw ν v hv
  refine ⟨⟨(u,c),hu,?_⟩,fun w _ hw' ↦ offset_of_invariance hinv w y hw',?_⟩
  · rintro ⟨w,d⟩ ⟨hw',hz⟩
    have he : d = c := (offset_of_invariance hinv w y hw').trans hmean.symm
    subst d
    exact Prod.ext (hunique w ⟨hw',hz⟩) rfl
  constructor
  · rintro ⟨w,⟨hw',_⟩,_⟩
    exact hinv _ _ (w.contMDiff.of_le (by simp)) y.continuous hw'
  · intro hz
    have he : c = 0 := by rw [hmean,hz,neg_zero]
    simp only [he,add_zero] at hv
    exact normalize_smooth hd hJ hw ν v hv

end MAKH.CTW
