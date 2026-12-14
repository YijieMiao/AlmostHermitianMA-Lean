module

public import MAKH.AscoliSolution
public import MAKH.ViscDensity

@[expose] public section

/-!
# Nondegeneracy in closedness for the continuity method

The comparison constants for the positive forms need not be uniform.
At each point a single background frame sees a limit of nonnegative
matrices with a nonzero determinant.
-/

noncomputable section
open Bundle Filter Topology Set Matrix Module
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- A limit of positive admissible two-forms of positive limiting density
is itself positive and has the prescribed top power. -/
theorem positive_limit {A : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (ha : ∀ i X Y, A i X Y = -A i Y X) (ht : ∀ i X Y, A i (j X) (j Y) = A i X Y)
    (hb : ∀ X Y, B X Y = -B Y X) (hB : ∀ X Y, B (j X) (j Y) = B X Y)
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (j X) (j Y) = χ X Y) (hpχ : ∀ X, X ≠ 0 → 0 < χ X (j X))
    (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (hp : ∀ i X, X ≠ 0 → 0 < A i X (j X))
    {f : ℕ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c)) (hpos : 0 < c)
    (he : ∀ i, realWedge (A i) (ha i) ^ n = f i • realWedge χ hs ^ n) :
    (∀ X, X ≠ 0 → 0 < B X (j X)) ∧ realWedge B hb ^ n = c • realWedge χ hs ^ n := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj χ hs htχ hpχ
  obtain ⟨e,he'⟩ := exists_adapted _ (frameJ_sq j hjj T)
    (frameJ_orthogonal j hjj χ hs T hT) hd
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).mul_const
    (frameMatrix j χ T e).det
  have heq : (frameMatrix j B T e).det = (c : ℂ) * (frameMatrix j χ T e).det :=
    tendsto_nhds_unique_of_eventuallyEq (frameMatrix_det_limit h j T e) hz
      (Eventually.of_forall fun i ↦
        (realWedge_equation j hjj (A i) (ha i) (ht i) T e he' (hp i) χ hs htχ hpχ
          (f i)).mp (he i))
  have hn : (frameMatrix j B T e).det ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
      (frameMatrix_posDef j hjj χ hs htχ T e he' hpχ).det_pos.ne'
  have hpB : (frameMatrix j B T e).PosSemidef := by
    apply (visc_frameMatrix_posSemidef_iff j hjj B hb hB T e he').mpr
    intro X
    by_cases hX : X = 0
    · simp [hX]
    exact ge_of_tendsto (h X (j X)) (Eventually.of_forall fun i ↦ (hp i X hX).le)
  refine ⟨?_,(visc_realWedge_equation j hjj B hb hB T e he' χ hs htχ c).mpr heq⟩
  intro X hX
  have hne : coordinates e (T.symm X) ≠ 0 := fun he0 ↦
    ((map_ne_zero_iff T.symm T.symm.injective).mpr hX)
      (coordinates_injective e (he0.trans (coordinates_zero e).symm))
  have hv := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (hpB.posDef_iff_det_ne_zero.mpr hn)).2 hne
  rw [frameMatrix_eval j hjj B hB T e he',T.apply_symm_apply] at hv
  exact (Complex.pos_iff.mp hv).1

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}
  {J : EndField E M} {ωg χ : TwoField E M}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {b : ℝ}

/-- Closedness for a genuine convergent family of normalized potentials,
without a common ellipticity assumption or a common density modulus. -/
theorem limit_solution (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hb : Tendsto β atTop (𝓝 b)) (hK : CoordinateCover p K)
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) (hconv : ChartConvergence p K φ ψ) :
    solution n hw hχ ψ f b := by
  have hnorm := normalized_uniform_limit (φ := φ)
    (fun i ↦ (hs i).1.continuous) (fun i ↦ (hs i).2.1) hconv.1
  have hc {u : M → ℝ} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u) (x : M) :=
    (chartAt E x).open_target.contDiffOn_iff.mp
      (potential_smoothOn h x (Subset.refl _)) (mem_chart_target E x)
  have hj := hconv.center hK (fun i ↦ (hs i).1) hv
  have ht (x : M) := frame_square hJ x (mem_extChartAt_target x)
  have hl (x : M) (X Y : E) :
      Tendsto (fun i ↦ potentialForm (φ i) (inFrame J) (atCenter ωg) x X Y) atTop
        (𝓝 (potentialForm ψ (inFrame J) (atCenter ωg) x X Y)) := by
    simp_rw [potentialForm_apply]
    exact tendsto_const_nhds.add (Chart.complexHessian_limit (fun i ↦ hc (hs i).1 x)
      (hc hv x) (frame_differentiable hJ x) (hj x).1 (hj x).2 X Y)
  have h (x : M) := positive_limit hd _ (ht x)
    (fun i ↦ potentialForm_skew (φ i) (inFrame J) (atCenter ωg) x (center_skew hw x))
    (fun i ↦ potentialForm_type (φ i) (inFrame J) (atCenter ωg) x (ht x) (center_type hw x))
    (potentialForm_skew ψ (inFrame J) (atCenter ωg) x (center_skew hw x))
    (potentialForm_type ψ (inFrame J) (atCenter ωg) x (ht x) (center_type hw x))
    (atCenter χ x) (center_skew hχ x) (center_type hχ x) (center_positive hχ x)
    (hl x) (fun i ↦ (hs i).2.2.1 x) ((Real.continuous_exp.tendsto _).comp ((hF x).add hb))
    (Real.exp_pos _) (fun i ↦ (hs i).2.2.2 x)
  exact ⟨hv,hnorm,fun x ↦ (h x).1,fun x ↦ (h x).2⟩

end MAKH.CTW
