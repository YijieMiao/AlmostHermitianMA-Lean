module

public import MAKH.GeoPathGlobal

@[expose] public section

noncomputable section

open MAKH.AH MAKH.Intrinsic MAKH.GeoPath Bundle Module Set Filter Topology
open scoped Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ,E)

/-- Proposition 2.3, full Hölder norm. In the seminorm the diagonal
contributes zero by the convention of division in the reals. -/
theorem holder_norm [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (R A : ℝ) (Ω : ℝ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      (⨆ x, |φ x|) + (⨆ x, ⨆ y, |φ x - φ y| / √(dist x y)) ≤ C := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  · obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
    obtain ⟨⟨H,hH,hholder⟩,_⟩ := global_estimates hd hn hj hw hχ hg hR hR'
      (hm.mono Ioc_subset_Icc_self) (fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)) hΩ A
    obtain ⟨B,hB,hzero⟩ := potential_bounds hd hj hw hχ A
    refine ⟨B+H,add_pos hB hH,?_⟩
    intro φ F b hs hF hmod
    refine add_le_add (ciSup_le ?_) (ciSup_le ?_)
    · intro x
      obtain ⟨hl,hu⟩ := hzero φ F b hs hF x
      exact abs_le.mpr ⟨hl,hu.trans hB.le⟩
    · intro x
      refine ciSup_le fun y ↦ ?_
      by_cases hxy : x = y
      · subst y
        rw [sub_self,abs_zero,zero_div]; exact hH.le
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (dist_pos.mpr hxy))).mpr
        (hholder φ F b hs hF hmod x y)
  · exact ⟨1,zero_lt_one,fun _ F _ _ _ hmod ↦ (hex ⟨F,hmod⟩).elim⟩

end MAKH.TwoPoint
