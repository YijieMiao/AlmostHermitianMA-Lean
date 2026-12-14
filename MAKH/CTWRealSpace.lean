module

public import MAKH.CTWLowerBoot
public import MAKH.CTWRealCoordinates
public import MAKH.CTWRealInclude

@[expose] public section

/-! Eliminate the smoothness premise on the second-order path
by the difference-quotient bootstrap for the actual MA operator. -/

noncomputable section
namespace MAKH.CTW

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff NNReal


open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {α : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The target is the full Hölder algebra; all localized partials are automatic.
Only the source Banach norm and a smooth-test estimate must still be supplied. -/
theorem smooth_of_holder_space (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ha : 0 < α) (ha' : α ≤ 1)
    (S : X →L[ℝ] C(M,ℝ)) (hi : Function.Injective S)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (S z))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, S x p = v p)
    (hH : ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ x : X, ∃ C,
      HolderOnWith C α (fderiv ℝ (fderiv ℝ (localPotential E (S x) p))) U)
    (hest : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      ∃ K : ℝ, 0 < K ∧ ∀ (x : X) (y : C(M,ℝ)) (C : ℝ≥0),
        ContMDiff I₀ 𝓘(ℝ) ∞ (S x) → HolderWith C α y →
        Canonical n hΩ (S x) y → ‖x‖ ≤ K * (‖y‖ + C + ‖S x‖))
    (htrace : ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T)
    : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  have hd' := Mollify.riemannian_chart_distance (E:=E) (M:=M)
  obtain ⟨ι,hι⟩ := HSpace.include_c2 hd' ha' S hu
  have hi' : Function.Injective ι := fun x z h => hi (by rw [← hι, ← hι, h])
  refine smooth_of_uniform_trace_two_boot hd hn hJ hw hχ hg (HSpace.ev M α) ι
    HSpace.injective HSpace.one HSpace.mul hi' (by simpa only [hι] using hu) (by simpa only [hι] using hinc)
    (by simpa only [hι] using HSpace.partials hd' ha ha' S hu hH) ?_ htrace
  intro Ω hΩ
  obtain ⟨K,hK,h⟩ := hest Ω hΩ
  refine ⟨K*2, by positivity, ?_⟩
  intro x y hx hc
  rw [hι] at hx hc ⊢
  have hy : ‖HSpace.ev M α y‖ ≤ ‖y‖ := norm_fst_le y.val
  have hb := h x _ _ hx (HSpace.holder y) hc
  refine hb.trans ?_
  rw [mul_assoc, coe_nnNorm]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (S x)]) hK.le

end MAKH.CTW
