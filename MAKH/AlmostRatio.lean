module

public import MAKH.CTWRegular
public import MAKH.MollifyMetric

@[expose] public section

/-! MA §2.1. Smooth dependence of the actual ratio of the two background
volumes. The additive normalizing constant disappears in differences. -/

noncomputable section
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong MAKH.CTW MAKH.Mollify Bundle Module Set Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Smooth
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

theorem background_ratio_smooth (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {G : M → ℝ} (hg : ∀ p, realWedge (atCenter ωg p) (center_skew hw p) ^ n =
      Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ G := by
  intro p
  let c := extChartAt 𝓘(ℝ,E) p
  let z := c p
  have hz : z ∈ c.target := mem_extChartAt_target p
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hne := realWedge_power_ne_zero hd _ (frame_square hJ p hz) _ (form_skew hχ p z)
    (form_type hχ p hz) (inFrameForm_positive hχ p hz)
  obtain ⟨v,hn⟩ : ∃ v : Fin (2*n) → E,
      wedgeEval v (realWedge (inFrameForm χ p z) (form_skew hχ p z) ^ n) ≠ 0 := by
    by_contra! hall
    exact hne (wedgeEval_ext (wedge_two_pow_mem (asRealWedge_mem _ _) n)
      (Submodule.zero_mem _) (fun v => by rw [map_zero]; exact hall v))
  have hs {A : TwoField E M} (hA : IsPositiveForm J A) :=
    contDiffAt_wedge_power (x := z) (m := ∞) (inFrameForm A p) (form_skew hA p)
      (fun X Y ↦ ((ho.contDiffOn_iff.mp (hA.1 p) hz).clm_apply
        (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))) n (wedgeEval v)
  have he : ContDiffAt ℝ ∞ (fun y ↦ Real.exp (G (c.symm y))) z := by
    apply ((hs hw).div (hs hχ) hn).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz,(hs hχ).continuousAt.eventually_ne hn] with y hy hy'
    apply (eq_div_iff hy').mpr
    let q := c.symm y
    have hq := mem_chart_source E q
    have h := realWedge_pull_smul _ _ _ _ _ _ (form_skew hw p y) (form_skew hχ p y)
      (fderiv ℝ (changeChart E p q) y) (change_form p q hy hq ωg)
      (change_form p q hy hq χ) (hg q)
    dsimp only
    rw [h,map_smul,smul_eq_mul]
  have hl : ContDiffAt ℝ ∞ (G ∘ c.symm) z := by
    simpa only [Real.log_exp,Function.comp_def] using he.log (Real.exp_pos _).ne'
  have hcp := contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) (n := ∞) (mem_chart_source E p)
  apply ((contMDiffAt_iff_contDiffAt.mpr hl).comp p hcp).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with y hy
  exact congrArg G (c.left_inv (show y ∈ c.source by simpa [c,mfld_simps] using hy)).symm

end Smooth

variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

theorem density_modulus (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ∃ f : M → ℝ, (∀ p, 0 < f p ∧
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
          f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
        ∀ (Ω : ℝ → ℝ) (r₀ : ℝ), (∀ x y, dist x y ≤ r₀ → |F x - F y| ≤ Ω (dist x y)) →
          ∀ x y, dist x y ≤ r₀ →
            |Real.log (f x) - Real.log (f y)| ≤ Ω (dist x y) + C * dist x y := by
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  obtain ⟨C,hC,hL⟩ := smooth_lipschitz riemannian_chart_distance
    (background_ratio_smooth hd hJ hw hχ hG)
  refine ⟨C,hC,?_⟩
  intro φ F b hs
  refine ⟨fun p ↦ Real.exp (F p + b - G p),fun p ↦ ⟨Real.exp_pos _,?_⟩,?_⟩
  · rw [hs.2.2.2 p,hG,smul_smul,← Real.exp_add,sub_add_cancel]
  intro Ω r₀ hΩ x y hxy
  rw [Real.log_exp,Real.log_exp,show F x + b - G x - (F y + b - G y) =
    (F x - F y) - (G x - G y) by ring]
  exact (abs_sub _ _).trans (add_le_add (hΩ x y hxy) (hL x y))

end MAKH.AH
