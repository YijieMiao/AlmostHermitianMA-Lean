module

public import MAKH.AlmostBounds

@[expose] public section

/-! Uniform b and density bounds from just the compact geometry and K_F.
The log ratio G has sign log(ωg^n / χ^n); the density f of the paper is
exp(F + b - G). -/

noncomputable section
open Bundle Filter Topology Matrix Metric Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

theorem ratio_le (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ C : ℝ, ∀ (p : M) (g : ℝ), realWedge (atCenter ωg p) (center_skew hw p) ^ n =
      Real.exp g • realWedge (atCenter χ p) (center_skew hχ p) ^ n → g ≤ C := by
  obtain ⟨K,hK,h⟩ := uniform_compare hJ hw hχ
  refine ⟨n * Real.log K,?_⟩
  intro p g he
  have hj := frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨V,A,_,hA,hdet,hq⟩ := matrix_of_density _ hj _
    (center_skew hw p) (center_type hw p) hd (center_positive hw p) _
    (center_skew hχ p) (center_type hχ p) (center_positive hχ p) _ he
  have ha : A ≤ K • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply matrix_order_of_quadratic hA.isHermitian (Matrix.PosDef.one.smul hK).isHermitian
    intro v
    rw [(hq v).1,smul_mulVec,one_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul,(hq v).2]
    let z := extChartAt 𝓘(ℝ,E) p p
    let X := V v
    change ωg _ (chartTangent p z X) (chartTangent p z (inFrame J p z X)) ≤
      K * χ _ (chartTangent p z X) (chartTangent p z (inFrame J p z X))
    rw [frame_intertwines J p (mem_extChartAt_target p)]
    exact h _ _
  have hl := Real.log_le_log (Complex.pos_iff.mp hA.det_pos).1 (det_mono_pos hA ha)
  rw [hdet, Real.log_exp,matrix_log_det_smul Matrix.PosDef.one hK,det_one,
    Complex.one_re,Real.log_one,zero_add,Fintype.card_fin] at hl
  exact hl

theorem ratio_bound (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ C : ℝ, ∀ (p : M) (g : ℝ), realWedge (atCenter ωg p) (center_skew hw p) ^ n =
      Real.exp g • realWedge (atCenter χ p) (center_skew hχ p) ^ n → |g| ≤ C := by
  obtain ⟨a,ha⟩ := ratio_le hd hJ hw hχ
  obtain ⟨b,hb⟩ := ratio_le hd hJ hχ hw
  refine ⟨max a b,fun p g h => ?_⟩
  have hn := hb p (-g) (by rw [h,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul])
  exact abs_le.mpr ⟨by linarith [le_max_right a b], (ha p g h).trans (le_max_left _ _)⟩

theorem density_bounds [Nonempty M] (hd : Module.finrank ℝ E = 2 * n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ p, |F p| ≤ K) → |b| ≤ C ∧ ∀ p, ∃ f : ℝ, Real.exp (-C) ≤ f ∧ f ≤ Real.exp C ∧
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
         f • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  obtain ⟨L,hL⟩ := ratio_bound hd hJ hw hχ
  obtain ⟨G,V,hG,_,hsol⟩ := common_frames hd hJ hw hχ
  have hg (p) := hL p _ (hG p)
  let C := max 1 (2*(K+L))
  refine ⟨C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro φ F b hs hF
  obtain ⟨A,ha⟩ := hsol φ F b hs
  obtain ⟨hb,hh⟩ := normalization_uniform (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) ha hF hg
  have hc : 2*(K+L) ≤ C := le_max_right _ _
  refine ⟨by linarith [abs_nonneg b],fun p => ?_⟩
  have hp := hh p
  rw [ha.2.2.2.2 p] at hp
  refine ⟨Real.exp (F p + b - G p),
    (Real.exp_le_exp.mpr (neg_le_neg hc)).trans hp.1,hp.2.trans (Real.exp_le_exp.mpr hc),?_⟩
  rw [hs.2.2.2 p,hG,smul_smul,←Real.exp_add,sub_add_cancel]

end MAKH.AH
