module

public import MAKH.CTWInvariant

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold

namespace MAKH.CTW
open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

omit [ConnectedSpace M] [T2Space M] in
/-- A derivative of the normalized volume path determines the canonical
linearization up to a constant. Its image has zero mean. -/
theorem canonical_of_path (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {hw : IsPositiveForm J ωg} (μ : Measure M) [IsProbabilityMeasure μ]
    (u : C^∞⟮I₀,M; ℝ⟯) (y : M → ℝ) {V : ℝ → M → ℝ}
    (hv : VolumePath n hw u V)
    (hdiff : ∀ p, HasDerivAt
      (fun t ↦ Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (y p) 0) :
    (∫ p, y p ∂μ) = 0 ∧ ∃ c : ℝ, Canonical n hw u (fun p ↦ y p + c) := by
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hJ hw u).exists
  obtain ⟨hfc,hpath⟩ := normalized_deriv (μ:=μ) hd hJ
    (u.contMDiff.of_le (by simp)) hv hf
  have he (p : M) : y p = f p - (∫ q, f q ∂μ) := (hdiff p).unique (hpath p)
  constructor
  · simp_rw [he]
    rw [integral_sub (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  · refine ⟨∫ p, f p ∂μ,?_⟩
    simpa only [he,sub_add_cancel] using hf

/-- Smooth solvability for the actual derivative of the normalized
log-volume path. Both probability laws are arbitrary and need not
coincide. This is a statement about directional derivatives. -/
theorem derivative_inverse (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (μ ν : Measure M)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    (∃! u : C^∞⟮I₀,M; ℝ⟯, (∫ p, u p ∂ν) = 0 ∧
      ∃ V : ℝ → M → ℝ, VolumePath n hw u V ∧ ∀ p, HasDerivAt
        (fun t ↦ Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (y p) 0) ↔
      (∫ p, y p ∂μ) = 0 := by
  constructor
  · rintro ⟨u,⟨_,V,hv,hdiff⟩,_⟩
    exact (canonical_of_path hd hJ μ u y hv hdiff).1
  intro hy0
  obtain ⟨_,_,_,h⟩ := smooth_nonhom hd hJ hw
  obtain ⟨⟨v,c⟩,⟨hv,hm⟩,hu⟩ := (h ν y hy).1
  obtain ⟨V,hV⟩ := (exists_unique_volumePath hd hJ hw v).exists
  have hh := (normalized_deriv (μ:=μ) hd hJ (v.contMDiff.of_le (by simp)) hV hv).2
  refine ⟨v,⟨hm,V,hV,fun p ↦ ?_⟩,?_⟩
  · have he : (∫ q, y q + c ∂μ) = c := by
      rw [integral_add (y.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _),
        integral_const,probReal_univ,one_smul,hy0,zero_add]
    simpa only [he,add_sub_cancel_right] using hh p
  · rintro u ⟨hu0,W,hW,hdiff⟩
    obtain ⟨d,hd'⟩ := (canonical_of_path hd hJ μ u y hW hdiff).2
    exact congrArg Prod.fst (hu (u,d) ⟨hd',hu0⟩)

end MAKH.CTW
