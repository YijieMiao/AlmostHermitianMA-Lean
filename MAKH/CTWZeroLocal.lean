module

public import MAKH.CTWZeroLog
public import MAKH.AbpPoincare

@[expose] public section

/-! The local oscillation of log(1-u) for normalized potentials.
Each fixed patch has its own center, independent of the representation
of the density by F and b. -/

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}

theorem log_patch_center (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (n : ℕ)
    (P : M × ℝ) (hp : validPatch E P) :
    ∃ (c : (M → ℝ) → ℝ) (C : ℝ), ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∫ x, |Real.log (1-u x)-c u| ∂patchMeasure μ P) ≤ C := by
  obtain ⟨p,R⟩ := P
  obtain ⟨D,hD,hd⟩ := local_poincare μ (z := chartAt E p p) (mul_pos two_pos hp.1)
  let s := (extChartAt 𝓘(ℝ,E) p).target
  have he : s = (chartAt E p).target := by simp [s,mfld_simps]
  have ho : IsOpen s := he.symm ▸ (chartAt E p).open_target
  have hs : closedBall (chartAt E p p) (2*R) ⊆ s := he.symm ▸ hp.2
  obtain ⟨B,h⟩ := log_chart_energy μ (mul_pos two_pos hp.1) ho hs (inFrameForm ωg p)
    (J := inFrame J p) (fun _ hx ↦ (ho.contDiffOn_iff.mp (hJ.1 p) hx).of_le (by simp))
    (fun _ hx ↦ frame_square hJ p hx) (hw.1 p).continuousOn
  have hcenter (u : M → ℝ) : ∃ c : ℝ, ∀ (F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∫ x, |Real.log (1-u x)-c| ∂patchMeasure μ (p,R)) ≤ D*B := by
    by_cases hsol : ∃ F b, solution n hw hχ u F b
    · obtain ⟨F,b,hu⟩ := hsol
      have hn (y) : u y ≤ 0 := (le_csSup (isCompact_range hu.1.continuous).bddAbove
        (mem_range_self y)).trans_eq hu.2.1
      let v := localPotential E u p
      have hv (x) (hx : x ∈ s) : ContDiffAt ℝ 2 v x :=
        (chartAt E p).open_target.contDiffOn_iff.mp
          (potential_smoothOn hu.1 p (Subset.refl _)) (he ▸ hx)
      have hl := h v hv (fun x _ ↦ hn _) (fun _ hx ↦ local_positive hJ hu p hx)
      obtain ⟨c,hc⟩ := hd (fun y ↦ Real.log (1-v y)) (fun x hx ↦ by
        refine (contDiffAt_const.sub ((hv x (hs hx)).of_le (by simp))).log ?_
        exact (sub_pos.mpr ((show v x ≤ 0 from hn _).trans_lt one_pos)).ne')
      refine ⟨c,fun _ _ _ ↦ ?_⟩
      have hg : Continuous (fun x ↦ |Real.log (1-u x)-c|) :=
        (((continuous_const.sub hu.1.continuous).log
          (fun x ↦ (sub_pos.mpr ((hn x).trans_lt one_pos)).ne')).sub continuous_const).abs
      rw [patchMeasure,integral_map
        (((chartAt E p).continuousOn_symm.mono hp.2).aemeasurable isClosed_closedBall.measurableSet)
        hg.aestronglyMeasurable]
      exact hc.trans (mul_le_mul_of_nonneg_left hl hD.le)
    · exact ⟨0,fun F b hu ↦ False.elim (hsol ⟨F,b,hu⟩)⟩
  choose c hc using hcenter
  exact ⟨c,D*B,hc⟩

end MAKH.Abp
