module

public import MAKH.CTWZeroGreen

@[expose] public section

/-! Comparison between a volume law given by continuous positive chart
densities and the explicit finite sum of coordinate measures in the ABP
argument. Neither a prior bound on the depth nor a metric-independent
lower bound on the volume density is required. -/

noncomputable section

namespace MAKH.Abp
open MAKH.AH MAKH.CTW Set Topology Metric Bundle MeasureTheory Module
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]

/-- Coordinate description of a volume measure, tested on compact
subsets of each chart. The density is chosen once for the whole chart. -/
def PositiveChartDensity (μ : Measure E) (ν : Measure M) : Prop :=
  ∀ p : M, ∃ d : E → ℝ, ContinuousOn d (chartAt E p).target ∧
    (∀ y ∈ (chartAt E p).target, 0 < d y) ∧
    ∀ s : Set E, IsCompact s → s ⊆ (chartAt E p).target →
      Measure.map (chartAt E p).symm ((μ.restrict s).withDensity (fun z ↦ ENNReal.ofReal (d z))) =
        ν.restrict ((chartAt E p).source ∩ (chartAt E p) ⁻¹' s)

variable {ν : Measure M}

omit [μ.IsAddHaarMeasure] in
theorem patch_domination (hν : PositiveChartDensity μ ν) (P : M × ℝ) (hp : validPatch E P) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c • patchMeasure μ P ≤ ν := by
  obtain ⟨d,hd,hpos,hvol⟩ := hν P.1
  let s := closedBall (chartAt E P.1 P.1) (2 * P.2)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hne : s.Nonempty := ⟨_,mem_closedBall_self (mul_nonneg (by norm_num) hp.1.le)⟩
  obtain ⟨y,hy,hmin⟩ := hs.exists_isMinOn hne (hd.mono hp.2)
  have hm : ENNReal.ofReal (d y) • μ.restrict s ≤
      (μ.restrict s).withDensity (fun z ↦ ENNReal.ofReal (d z)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hs.isClosed.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hmin hz)
  have he : AEMeasurable (chartAt E P.1).symm (μ.restrict s) :=
    ((chartAt E P.1).continuousOn_symm.mono hp.2).aemeasurable hs.isClosed.measurableSet
  have h := Measure.map_mono_of_aemeasurable hm
    (he.mono_ac (withDensity_absolutelyContinuous _ _))
  rw [Measure.map_smul _ he, hvol s hs hp.2] at h
  exact ⟨d y,hpos _ (hp.2 hy),h.trans Measure.restrict_le_self⟩

variable [CompactSpace M] [IsFiniteMeasure ν]

/-- Summation over all members, including repeated entries in the list.
The constant depends on the fixed list and the two measures only. -/
theorem integral_atlas_le (hν : PositiveChartDensity μ ν) (W : List (M × ℝ))
    (hW : ∀ P ∈ W, validPatch E P) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : M → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫ x, g x ∂atlasMeasure μ W) ≤ C * ∫ x, g x ∂ν := by
  induction W with
  | nil =>
    refine ⟨1,one_pos,fun g _ hg ↦ ?_⟩
    simpa [atlasMeasure] using (integral_nonneg (μ := ν) hg)
  | cons P W ih =>
    obtain ⟨c,hc,hp⟩ := patch_domination μ hν P (hW P (by simp))
    obtain ⟨C,hC,h⟩ := ih (fun R hR ↦ hW R (List.mem_cons_of_mem _ hR))
    refine ⟨c⁻¹ + C,by positivity,?_⟩
    intro g hg hn
    have hi (m : Measure M) [IsFiniteMeasure m] : Integrable g m :=
      memLp_one_iff_integrable.mp (ContinuousMap.memLp m ℝ (⟨g,hg⟩ : C(M,ℝ)))
    have hpatch : IsFiniteMeasure (patchMeasure μ P) := by
      have he := atlasMeasure_finite (M := M) μ [P]
      simpa only [atlasMeasure,List.map_singleton,List.sum_singleton] using he
    have hrest := atlasMeasure_finite μ W
    have h₁ := integral_mono_measure hp (ae_of_all _ hn) (hi ν)
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at h₁
    change (∫ x, g x ∂(patchMeasure μ P + atlasMeasure μ W)) ≤ _
    rw [integral_add_measure (hi _) (hi _),add_mul]
    exact add_le_add ((le_inv_mul_iff₀ hc).mpr h₁) (h g hg hn)


variable [Nonempty M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

omit [IsFiniteMeasure ν] in
/-- The C⁰ conclusion of MA §2.1, conditional only on the specified
linear Green theory for the fixed background. In particular no integral
estimate for solutions and no prior C⁰ estimate appears as an input. -/
theorem c0_of_green [IsProbabilityMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) {w : M → ℝ} (hc : Continuous w)
    {G : M → M → ℝ} (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 := by
  obtain ⟨L,_,hL⟩ := l1_of_green hd hJ hw hc hg hi ha hb
  apply c0_of_atlas_integral μ hd hJ hw hχ K
  intro W hW
  obtain ⟨D,hD,hdom⟩ := integral_atlas_le μ hν W hW
  refine ⟨D*L,?_⟩
  intro φ F b hs _
  exact (hdom _ φ.continuous.abs (fun _ ↦ abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hL φ hs.1 hs.2.1 hs.2.2.1) hD.le)

end MAKH.Abp
