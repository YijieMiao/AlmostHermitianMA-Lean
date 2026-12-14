module

public import MAKH.AlmostUnique

@[expose] public section

/-! The test convention of §4.4. Maximizing v-q allows arbitrary additive
constants in q. The density is the coefficient of χⁿ, with no frame choices.
A lower test outside the closed positive cone imposes no restriction. -/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

def testDensity (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (p : M) (z : E) (q : E → ℝ) (r : ℝ) : Prop :=
  realWedge (localForm (inFrame J p) (inFrameForm ωg p) q z)
    (localForm_skew (form_skew hw p z)) ^ n =
      r • realWedge (inFrameForm χ p z) (form_skew hχ p z) ^ n

def testCone (J : EndField E M) (ωg : TwoField E M) (p : M) (z : E) (q : E → ℝ) : Prop :=
  ∀ X, 0 ≤ localForm (inFrame J p) (inFrameForm ωg p) q z X (inFrame J p z X)

def viscosity (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (v F : M → ℝ) (c : ℝ) : Prop :=
  Continuous v ∧ sSup (range v) = 0 ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt 𝓘(ℝ,E) p).target →
    ∀ q : E → ℝ, ContDiffAt ℝ 2 q z →
      (IsLocalMax (localPotential E v p - q) z →
        testCone J ωg p z q ∧ ∃ r, testDensity n hw hχ p z q r ∧
          Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c) ≤ r) ∧
      (IsLocalMin (localPotential E v p - q) z →
        testCone J ωg p z q → ∃ r, testDensity n hw hχ p z q r ∧
          r ≤ Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c))

variable [IsManifold 𝓘(ℝ, E) ∞ M] {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ v F : M → ℝ} {b c : ℝ}

theorem testDensity_center (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) {p : M} {r : ℝ}
    (he : testDensity n hw hχ p (chartAt E p p) (localPotential E φ p) r) :
    r = Real.exp (F p + b) := by
  obtain ⟨_,_,huniq⟩ := volume_ratio _ (frame_square hJ p (mem_extChartAt_target p)) hd
    _ _ (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
    (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
  have hne : realWedge (atCenter χ p) (center_skew hχ p) ^ n ≠ 0 := by
    intro hz
    have h0 := huniq 0 (by simp only [hz,smul_zero])
    have h1 := huniq 1 (by simp only [hz,smul_zero])
    exact zero_ne_one (h0.trans h1.symm)
  exact (smul_left_inj hne).mp (he.symm.trans (hu.2.2.2 p))

theorem viscosity_constant [CompactSpace M] [Nonempty M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : viscosity n hw hχ v F c) : c = b := by
  have ht (p : M) := hv.2.2 p _ (mem_extChartAt_target p) (localPotential E φ p)
    ((chartAt E p).open_target.contDiffOn_iff.mp (potential_smoothOn hu.1 p (Subset.refl _))
      ((chartAt E p).map_source (mem_chart_source E p)))
  have hc := (hv.1.sub hu.1.continuous).continuousOn (s := univ)
  apply le_antisymm
  · obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc
    have hmax : IsLocalMax (localPotential E v p - localPotential E φ p) (chartAt E p p) := by
      apply Eventually.of_forall
      intro z
      simp only [Pi.sub_apply,localPotential,Function.comp_apply,
        (chartAt E p).left_inv (mem_chart_source E p)]
      exact hp (mem_univ _)
    obtain ⟨r,he,hr⟩ := ((ht p).1 hmax).2
    rw [testDensity_center hd hJ hu he, (extChartAt 𝓘(ℝ,E) p).left_inv
      (mem_extChartAt_source p),Real.exp_le_exp] at hr
    exact le_of_add_le_add_left hr
  · obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc
    have hmin : IsLocalMin (localPotential E v p - localPotential E φ p) (chartAt E p p) := by
      apply Eventually.of_forall
      intro z
      simp only [Pi.sub_apply,localPotential,Function.comp_apply,
        (chartAt E p).left_inv (mem_chart_source E p)]
      exact hp (mem_univ _)
    have hcone : testCone J ωg p (chartAt E p p) (localPotential E φ p) := by
      intro X
      by_cases he : X = 0
      · simp [he]
      exact (hu.2.2.1 p X he).le
    obtain ⟨r,he,hr⟩ := (ht p).2 hmin hcone
    rw [testDensity_center hd hJ hu he, (extChartAt 𝓘(ℝ,E) p).left_inv
      (mem_extChartAt_source p),Real.exp_le_exp] at hr
    exact le_of_add_le_add_left hr

end MAKH.AH
