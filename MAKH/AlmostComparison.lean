module

public import MAKH.AlmostEquation
public import MAKH.Comparison

@[expose] public section

/-! A single choice of ωg-unitary coordinates for all potentials at each
point. It is made before F, b and the potential are introduced. -/

noncomputable section
open Bundle Filter Topology Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.AH
open MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

theorem fixed_frame (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (hd : Module.finrank ℝ E = 2 * n)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ X Y, B X Y = -B Y X) (htb : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpb : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    ∃ V : (Fin n → ℂ) → E, Function.Bijective V ∧
      (∀ v, (star v ⬝ᵥ v).re = B (V v) (j (V v))) ∧
      ∀ (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X),
      (∀ X Y, A (j X) (j Y) = A X Y) → (∀ X, X ≠ 0 → 0 < A X (j X)) →
      ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosDef ∧
        (∀ v, (star v ⬝ᵥ P *ᵥ v).re = A (V v) (j (V v))) ∧
        ∀ r : ℝ, realWedge A ha ^ n = r • realWedge B hb ^ n ↔ P.det = (r : ℂ) := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj B hb htb hpb
  have ho := frameJ_orthogonal j hjj B hb T hT
  obtain ⟨e, he⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  have hu : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htb T hT, fundamental_matrix _ ho e he]
  let f := Equiv.ofBijective (coordinates e) ⟨coordinates_injective e, coordinates_surjective e⟩
  have hv (v : Fin n → ℂ) : coordinates e (f.symm v) = v := f.apply_symm_apply v
  refine ⟨T ∘ f.symm,T.bijective.comp f.symm.bijective,?_,?_⟩
  · intro v
    have h := frameMatrix_eval j hjj B htb T e he (f.symm v) (f.symm v)
    rw [hu,hv,one_mulVec] at h
    exact congrArg Complex.re h
  · intro A ha ht hp
    refine ⟨_,frameMatrix_posDef j hjj A ha ht T e he hp,?_,?_⟩
    · intro v
      have h := frameMatrix_eval j hjj A ht T e he (f.symm v) (f.symm v)
      rw [hv] at h
      exact congrArg Complex.re h
    · intro r
      rw [realWedge_equation j hjj A ha ht T e he hp B hb htb hpb,hu,det_one,mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M}

theorem common_frames (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ (G : M → ℝ) (V : M → (Fin n → ℂ) → E),
      (∀ p, realWedge (atCenter ωg p) (center_skew hw p) ^ n =
        Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) ∧
      (∀ p, Function.Bijective (V p)) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
        ∃ A, InUnitaryCoordinates (inFrame J) V G F φ b A := by
  obtain ⟨G,hg⟩ := (background_ratio hd hJ hw hχ).exists
  have hj (p : M) := frame_square hJ p (mem_extChartAt_target p)
  choose V hbij hunit hframe using fun p => fixed_frame _ (hj p) hd _
    (center_skew hw p) (center_type hw p) (center_positive hw p)
  refine ⟨G,V,hg,hbij,?_⟩
  intro φ F b hs
  choose A hpos he hdet using fun p => hframe p _
    (potentialForm_skew φ _ _ p (center_skew hw p))
    (potentialForm_type _ _ _ _ (hj p) (center_type hw p)) (hs.2.2.1 p)
  refine ⟨A,hs.1.continuous,?_,hpos,?_,?_⟩
  · intro p
    have h := hs.1 p
    rw [contMDiffAt_iff_source] at h
    have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
    rw [hr,contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at h
    exact h
  · intro p v
    rw [he,hunit p,potentialForm_apply]
    rfl
  · intro p
    have h := (hdet p (Real.exp (F p + b - G p))).mp (by
      rw [hs.2.2.2 p,hg,smul_smul,← Real.exp_add,sub_add_cancel])
    rw [h,Complex.ofReal_re]

theorem constant_unique [CompactSpace M] [Nonempty M]
    (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ ψ F : M → ℝ} {b c : ℝ} (hu : solution n hw hχ φ F b)
    (hv : solution n hw hχ ψ F c) : b = c := by
  obtain ⟨G,V,_,_,h⟩ := common_frames hd hJ hw hχ
  obtain ⟨A,hA⟩ := h φ F b hu
  obtain ⟨B,hB⟩ := h ψ F c hv
  exact normalization_unique (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hA hB

end MAKH.AH
