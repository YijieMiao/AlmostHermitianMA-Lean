module

public import MAKH.CTWSolveOpen

@[expose] public section
noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg}
  [CompactSpace M] [ConnectedSpace M]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]


variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Exact compatibility criterion and bounded inverse on the normalized space,
conditional on surjectivity of one negative shift. The measure is constructed
on the manifold and works for every continuous geometric trace. -/
theorem solve_of_shift (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c) (he : ∀ p, ev e p = 1)
    {s : ℝ} (hs : 0 < s) (hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y)) :
    ∃ (μ : Measure M) (R : Y ≃L[ℝ] X), IsProbabilityMeasure μ ∧
      (∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0) ∧
      ∀ y : Y, m (R y) = -(∫ p, ev y p ∂μ) ∧
        L (R y) = y - (∫ p, ev y p ∂μ) • e ∧
        ((∃ x, L x = y) ↔ (∫ p, ev y p ∂μ) = 0) ∧
        ((∫ p, ev y p ∂μ) = 0 → ∃! x, L x = y ∧ m x = 0) := by
  obtain ⟨μ,hμ,h⟩ := exists_invariant hd hJ hw
  obtain ⟨V,hV⟩ := inverse_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsur
  refine ⟨μ, V.symm, hμ, h, fun y => ?_⟩
  have hc0 (x : X) : (∫ p, ev (L x) p ∂μ) = 0 :=
    h _ _ (hu x) (ev (L x)).continuous (hc x)
  have hV' : L (V.symm y) = y + m (V.symm y) • e :=
    eq_add_of_sub_eq ((hV _).symm.trans (V.apply_symm_apply _))
  have hp (p : M) : ev (L (V.symm y)) p = ev y p + m (V.symm y) := by
    rw [hV', map_add, map_smul]
    change ev y p + m (V.symm y) * ev e p = _
    rw [he, mul_one]
  have hmean : m (V.symm y) = -(∫ p, ev y p ∂μ) := by
    have h0 := hc0 (V.symm y)
    simp only [hp] at h0
    rw [integral_add ((ev y).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hL : L (V.symm y) = y - (∫ p, ev y p ∂μ) • e := by
    rw [hV',hmean,neg_smul,sub_eq_add_neg]
  refine ⟨hmean,hL,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,rfl⟩
    exact hc0 x
  · intro h0
    exact ⟨V.symm y, by rw [hL,h0,zero_smul,sub_zero]⟩
  · intro h0
    refine ⟨V.symm y,⟨by rw [hL,h0,zero_smul,sub_zero],by rw [hmean,h0,neg_zero]⟩,?_⟩
    rintro x ⟨hx,hx'⟩
    apply V.injective
    rw [hV, V.apply_symm_apply, hx, hx', zero_smul, sub_zero]

end MAKH.CTW
