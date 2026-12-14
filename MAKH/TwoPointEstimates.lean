module

public import MAKH.TwoPointGeometry

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]

/-- MA Proposition 2.3, first two assertions, conditional on background
frame estimates. Neither the frame hypotheses nor the geometric constants depend
on the solution, the density or any derivative of the density. -/
theorem estimates_of_paired_frames (hd : finrank ℝ E = 2*n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    {i : Fin n} {D T R : ℝ} (hT : 0 < T) (hframe : PairedFrames j ωg i D T)
    (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x‖ ≤ G) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ,E))
    (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)
  obtain ⟨K,R₀,hK,hR₀,hprov⟩ := provider_of_paired_frames hj hw hχ hT hframe
  let r := min R R₀
  have hr : 0 < r := lt_min hR hR₀
  have hr' : r ≤ R := min_le_left _ _
  have hsub : Ioc 0 r ⊆ Ioc 0 R := Ioc_subset_Ioc le_rfl hr'
  have hsmall {F : M → ℝ} (h : IsDataModulus F Ω R) : IsDataModulus F Ω r := by
    have hsub' : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc le_rfl hr'
    exact ⟨hr,hr'.trans hR',fun t ht => h.2.2.1 t (hsub' ht),h.2.2.2.1.mono hsub',
      h.2.2.2.2.1,hΩ,fun x y hxy => h.2.2.2.2.2.2 x y (hxy.trans hr')⟩
  obtain ⟨⟨H,hH,hh⟩,hgrad⟩ := estimates_of_local_jets hd hj hw hχ hK hr (hr'.trans hR')
    (hprov r (min_le_right _ _)) (hm.mono hsub) (fun t ht => hn t (hsub ht)) hΩ A
  refine ⟨⟨H,hH,fun φ F b hs hF hf => hh φ F b hs hF (hsmall hf)⟩,?_⟩
  intro hi
  obtain ⟨G,hG,hg⟩ := hgrad (MeasureTheory.IntegrableOn.mono_set hi hsub)
  exact ⟨G,hG,fun φ F b hs hF hf => hg φ F b hs hF (hsmall hf)⟩

end MAKH.TwoPoint

