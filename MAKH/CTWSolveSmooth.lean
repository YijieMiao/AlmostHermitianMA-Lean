module

public import MAKH.CTWSolveCanonical

@[expose] public section

noncomputable section

open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace MAKH.CTW

open SobolevH1 AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

/-- For every continuous forcing there is a unique weak solution at a
sufficiently large shift. A smooth function represents it precisely when
that function solves the original shifted trace equation pointwise. -/
theorem smooth_representatives (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      ∀ s : ℝ, 1 + ‖b‖^2 ≤ 2*s → ∀ y : C(M,ℝ),
        ∃ u : SobolevH1 I₀ M,
          WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • y)) u ∧
          ∀ v : C^∞⟮I₀, M; ℝ⟯,
            ofSmooth v = u ↔ Canonical n hw v (fun p => y p + s * v p) := by
  obtain ⟨b,hg₀,hsol⟩ := canonical_H1 hd hJ hw hg
  refine ⟨b,fun s hs y => ?_⟩
  have h₀ : ∃! u, WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • y)) u := by
    rw [map_smul]
    exact hsol _ hs _
  obtain ⟨u,hu,hu'⟩ := h₀
  refine ⟨u,hu,fun v => ?_⟩
  let p : M := Classical.arbitrary M
  obtain ⟨_,f,_,hf,hc,_⟩ := exists_normalized_deriv (μ:=Measure.dirac p)
    hd hJ hw (v.contMDiff.of_le (by simp))
  let F : C(M,ℝ) := ⟨f,hc⟩
  let z := F - s • (v : C(M,ℝ))
  have hv : WeakShift b (2*s) (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • z)) (ofSmooth v) := by
    rw [weakShift_iff]
    intro w
    have hG := (weakShift_iff ..).mp (hg₀ v F hf) w
    rw [shiftForm_apply] at hG ⊢
    simp only [z,toLp_ofSmooth,map_smul,map_sub,inner_sub_left,real_inner_smul_left] at hG ⊢
    linear_combination hG
  constructor
  · intro he
    rw [he] at hv
    have hz : z = y := smul_right_injective C(M,ℝ)
      (by norm_num : (-2 : ℝ) ≠ 0) (forcing_unique hv hu)
    have hh : f = fun q => y q + s * v q := by
      funext q
      exact eq_add_of_sub_eq (congrArg (fun k : C(M,ℝ) => k q) hz)
    rw [← hh]
    exact hf
  · intro he
    have hh := (exists_unique_canonical hd hJ hw v).unique hf he
    have hz : z = y := by
      ext q
      change f q - s * v q = y q
      rw [hh,add_sub_cancel_right]
    rw [hz] at hv
    exact hu' _ hv

end MAKH.CTW
