module

public import MAKH.CTWSolveLaw
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.Metrizable

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold

namespace MAKH.CTW
open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

omit [ConnectedSpace M] in
/-- Equality of the integrals against all smooth real functions determines
a probability measure on a compact manifold. -/
theorem eq_of_smooth_integrals {μ ν : Measure M} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C^∞⟮I₀,M; ℝ⟯, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have hmet := Manifold.metrizableSpace I₀ M
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,_⟩ := f.continuous.exists_contMDiff_approx I₀ ⊤
    (continuous_const (y:=ε/2)) (fun _ ↦ half_pos hε)
  have hbound (τ : Measure M) [IsProbabilityMeasure τ] :
      dist (∫ x, g x ∂τ) (∫ x, f x ∂τ) ≤ ε/2 := by
    have he : ∀ᵐ x ∂τ, ‖g x - f x‖ ≤ ε/2 :=
      Eventually.of_forall fun x ↦ by simpa only [dist_eq_norm] using! (hg x).le
    have hb := norm_integral_le_of_norm_le_const he
    rw [probReal_univ,mul_one,integral_sub (g.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) f.integrable] at hb
    rwa [dist_eq_norm]
  have hm := hbound μ
  rw [h g,dist_comm] at hm
  exact (dist_triangle _ _ _).trans ((add_le_add hm (hbound ν)).trans (by linarith))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}

omit [ConnectedSpace M] [T2Space M] [IsManifold I₀ ∞ M] in
/-- The additive offset for a smooth solve is the negative mean of the
datum under any probability measure annihilating the linearization. -/
theorem offset_of_invariance {hw : IsPositiveForm J ωg}
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinv : ∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
      Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0)
    (v : C^∞⟮I₀,M; ℝ⟯) (y : C(M,ℝ)) {c : ℝ}
    (hv : Canonical n hw v (fun p ↦ y p + c)) :
    c = -(∫ p, y p ∂μ) := by
  have h := hinv v _ (v.contMDiff.of_le (by simp))
    (y.continuous.add continuous_const) hv
  change (∫ p, y p + c ∂μ) = 0 at h
  rw [integral_add (y.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _),
    integral_const,probReal_univ,one_smul] at h
  exact eq_neg_of_add_eq_zero_right h

omit [T2Space M] in
/-- Mean-zero representative for any fixed probability law, without
requiring that it annihilate the linearization. -/
theorem normalize_smooth (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ν : Measure M) [IsProbabilityMeasure ν] (v : C^∞⟮I₀,M; ℝ⟯)
    {f : M → ℝ} (hv : Canonical n hw v f) :
    ∃! u : C^∞⟮I₀,M; ℝ⟯, Canonical n hw u f ∧ (∫ p, u p ∂ν) = 0 := by
  let k := ∫ p, v p ∂ν
  let z : M → ℝ := fun _ ↦ k
  let u : C^∞⟮I₀,M; ℝ⟯ := ⟨(⇑v - z),v.contMDiff.sub contMDiff_const⟩
  have hu : Canonical n hw u f := by
    have he := Canonical.sub hd hJ (v.contMDiff.of_le (by simp))
      (contMDiff_const (c:=k)) hv (canonical_constant hd hJ hw k)
    rw [sub_zero] at he
    exact he
  have hm : (∫ p, u p ∂ν) = 0 := by
    change (∫ p, v p - k ∂ν) = 0
    rw [integral_sub (v.contMDiff.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    exact sub_self _
  refine ⟨u,⟨hu,hm⟩,?_⟩
  rintro w ⟨hw',hm'⟩
  have he := Canonical.sub hd hJ (w.contMDiff.of_le (by simp))
    (u.contMDiff.of_le (by simp)) hw' hu
  rw [sub_self] at he
  have hz : (∫ p, (⇑w - ⇑u) p ∂ν) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (w.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (u.contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),hm,hm',sub_self]
  have hwu := normalized_kernel hd hJ
    ((w.contMDiff.sub u.contMDiff).of_le (by simp)) he hz
  ext x
  exact sub_eq_zero.mp (congrFun hwu x)

end MAKH.CTW
