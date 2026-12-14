module

public import MAKH.CTWZeroGlobal

@[expose] public section

/-! The C⁰ assertion of MA §2.1 and the normalized zero-order estimate
in the single-background convention of Chu–Tosatti–Weinkove. Neither
statement requires a measure supplied by the caller. -/

noncomputable section

namespace MAKH.AH
open MAKH.Intrinsic MAKH.Abp Module Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

theorem potential_bounds (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact c0_uniform (Measure.addHaar : Measure E) hd hJ hw hχ K

/-- The CTW normalization has a single background and no additional b.
The datum in this statement is the entire log density relative to ωg. -/
theorem ctw_zero_order (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ), solution n hw hw φ F 0 →
      (∀ x, |F x| ≤ K) → ∀ y, |φ y| ≤ C := by
  obtain ⟨C,hC,h⟩ := potential_bounds hd hJ hw hw K
  refine ⟨C,hC,?_⟩
  intro φ F hs hF y
  obtain ⟨hl,hr⟩ := h φ F 0 hs hF y
  exact abs_le.mpr ⟨hl,hr.trans hC.le⟩

/-- The three uniform bounds of MA, lines 337–339, with a common
constant chosen before the datum, solution, and normalization constant. -/
theorem uniform_zero_order (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ p, |F p| ≤ K) → |b| ≤ C ∧ ∀ p, (-C ≤ φ p ∧ φ p ≤ 0) ∧
        ∃ f : ℝ, Real.exp (-C) ≤ f ∧ f ≤ Real.exp C ∧
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
         f • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  obtain ⟨A,hA,h⟩ := potential_bounds hd hJ hw hχ K
  obtain ⟨B,_,h'⟩ := density_bounds hd hJ hw hχ K
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro φ F b hs hF
  obtain ⟨hb,hf⟩ := h' φ F b hs hF
  refine ⟨hb.trans (le_max_right _ _),?_⟩
  intro p
  obtain ⟨hl,hr⟩ := h φ F b hs hF p
  obtain ⟨f,hfl,hfr,he⟩ := hf p
  exact ⟨⟨(neg_le_neg (le_max_left A B)).trans hl,hr⟩,f,
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right A B))).trans hfl,
    hfr.trans (Real.exp_le_exp.mpr (le_max_right A B)),he⟩

end MAKH.AH
