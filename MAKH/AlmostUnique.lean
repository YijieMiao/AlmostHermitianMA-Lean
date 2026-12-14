module

public import MAKH.AlmostChange
public import MAKH.IntrinsicPull

@[expose] public section

/-! The classical uniqueness assertion for (1.1). First pull the center
equation back to any point of any chart, then apply local ellipticity
and the strong maximum principle to the difference of the potentials. -/

noncomputable section
open Bundle Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Riemannian MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem form_skew (hw : IsPositiveForm J ωg) (p : M) (z X Y : E) :
    inFrameForm ωg p z X Y = -inFrameForm ωg p z Y X := hw.2.1 _ _ _

theorem form_type (hw : IsPositiveForm J ωg) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (X Y : E) :
    inFrameForm ωg p z (inFrame J p z X) (inFrame J p z Y) = inFrameForm ωg p z X Y := by
  change ωg _ (chartTangent p z (inFrame J p z X)) (chartTangent p z (inFrame J p z Y)) =
    ωg _ (chartTangent p z X) (chartTangent p z Y)
  rw [frame_intertwines J p hz,frame_intertwines J p hz,hw.2.2.1]

variable [FiniteDimensional ℝ E]
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ ψ F : M → ℝ} {b c : ℝ}

theorem local_positive (hJ : IsComplexField J) (hu : solution n hw hχ φ F b)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (X : E) (hx : X ≠ 0) :
    0 < localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z X
      (inFrame J p z X) := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  rw [change_potential p q hz hq hu.1 hJ,change_intertwines p q hz hq]
  exact hu.2.2.1 q _ (fun he => hx ((change_injective p q hz hq)
    (he.trans (map_zero _).symm)))

theorem local_equation (hJ : IsComplexField J) (hu : solution n hw hχ φ F b)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    realWedge (localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z)
        (localForm_skew (form_skew hw p z)) ^ n =
      Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + b) •
        realWedge (inFrameForm χ p z) (form_skew hχ p z) ^ n := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  exact realWedge_pull_smul _ _ _ _ (potentialForm_skew φ (inFrame J) _ q (center_skew hw q))
    (center_skew hχ q) _ _ (fderiv ℝ (changeChart E p q) z)
    (change_potential p q hz hq hu.1 hJ ωg) (change_form p q hz hq χ) (hu.2.2.2 q)

theorem chart_comparison (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : solution n hw hχ ψ F b) (p : M) :
    EqualVolumeOn n (extChartAt 𝓘(ℝ,E) p).target (inFrame J p)
      (inFrameForm ωg p) (localPotential E φ p) (localPotential E ψ p) := by
  have hsub : (extChartAt 𝓘(ℝ,E) p).target ⊆ (chartAt E p).target := by simp [mfld_simps]
  refine ⟨(hJ.1 p).of_le (by simp),(hw.1 p).continuousOn,
    potential_smoothOn hu.1 p hsub,potential_smoothOn hv.1 p hsub,
    fun z hz => frame_square hJ p hz,fun z hz => form_type hw p hz,
    fun z hz => local_positive hJ hu p hz,fun z hz => local_positive hJ hv p hz,
    fun z _ => form_skew hw p z,fun z hz => ?_⟩
  exact (local_equation hJ hu p hz).trans (local_equation hJ hv p hz).symm

theorem solution_unique [CompactSpace M] [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hωg : IsPositiveForm J ωg) (hχ' : IsPositiveForm J χ)
    (hu : solution n hωg hχ' φ F b) (hv : solution n hωg hχ' ψ F c) :
    φ = ψ ∧ b = c := by
  have hb := constant_unique hd hJ hωg hχ' hu hv
  subst c
  refine ⟨normalized_unique_of_forms hd hu.1.continuous hv.1.continuous hu.2.1 hv.2.1 ?_,rfl⟩
  intro p
  exact ⟨_,_,_,by simpa [mfld_simps] using (chartAt E p).open_target,
    mem_extChartAt_target p,by simp [mfld_simps],chart_comparison hJ hu hv p⟩

end MAKH.AH
