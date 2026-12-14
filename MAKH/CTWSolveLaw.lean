module

public import MAKH.CTWSolveLinear
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped CompactlySupported Manifold ContDiff

namespace MAKH.CTW

/-- A vector space of functions none of which is strictly negative admits a
probability measure annihilating the whole space. -/
theorem exists_annihilator {A : Type*} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    (S : Submodule ℝ C_c(A, ℝ)) (hs : ∀ f ∈ S, ∃ p, 0 ≤ f p) :
    ∃ μ : Measure A, IsProbabilityMeasure μ ∧ ∀ f ∈ S, ∫ p, f p ∂μ = 0 := by
  have peak (f : C_c(A, ℝ)) : ∃ p : A, ∀ x, f x ≤ f p := by
    obtain ⟨p, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
    exact ⟨p,fun x => h (mem_univ x)⟩
  choose p hp using peak
  obtain ⟨g,hg,hd⟩ := exists_extension_of_le_sublinear
    ⟨S,(0 : S →ₗ[ℝ] ℝ)⟩ (fun f => f (p f))
    (fun c hc f => le_antisymm (mul_le_mul_of_nonneg_left (hp f _) hc.le) (hp (c • f) _))
    (fun f g => add_le_add (hp f _) (hp g _)) (fun f => by
      obtain ⟨x,hx⟩ := hs f.val f.property
      exact hx.trans (hp _ _))
  let Λ : C_c(A, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := g
      map_add' := map_add g
      map_smul' := map_smul g
      monotone' := by
        intro f k h
        have h1 := hd (f-k)
        rw [map_sub] at h1
        exact sub_nonpos.mp (h1.trans (sub_nonpos.mpr (h _))) }
  let o : C_c(A, ℝ) :=
    { toFun := 1
      hasCompactSupport' := HasCompactSupport.of_compactSpace 1 }
  have ho : g o = 1 := by
    have h := hd (-o)
    rw [map_neg] at h
    exact le_antisymm (hd o) (neg_le_neg_iff.mp h)
  refine ⟨RealRMK.rieszMeasure Λ, ⟨?_⟩, fun f hf =>
    (RealRMK.integral_rieszMeasure Λ f).trans (hg ⟨f,hf⟩)⟩
  have he : (∫ _ : A, (1 : ℝ) ∂RealRMK.rieszMeasure Λ) = 1 :=
    (RealRMK.integral_rieszMeasure Λ o).trans ho
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real] using he

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f ζ g : M → ℝ}

variable [CompactSpace M] [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Existence of an invariant probability for the linearized MA operator,
without a smooth adjoint density as an input. -/
theorem exists_invariant (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hω u f → ∫ p, f p ∂μ = 0 := by
  have hmul (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u) (c : ℝ) :
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (c • u) := by
    have hs : ContDiff ℝ 2 (fun r : ℝ => c * r) := contDiff_const.mul contDiff_id
    exact hs.contMDiff.comp hu
  let S : Submodule ℝ C_c(M, ℝ) :=
    { carrier := {f | ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u ∧ Canonical n hω u f}
      zero_mem' := ⟨fun _ => 0, contMDiff_const, canonical_constant hd hJ hω 0⟩
      add_mem' := by
        rintro f g ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
        refine ⟨u + v, hu.add hv, ?_⟩
        have h := Canonical.sub hd hJ hu (hmul _ hv (-1 : ℝ)) hf
          (Canonical.smul hd hJ hg (-1))
        change Canonical n hω (u+v) (⇑f + ⇑g)
        simpa only [neg_smul, one_smul, sub_neg_eq_add] using h
      smul_mem' := by
        rintro c f ⟨u,hu,hf⟩
        exact ⟨c • u, hmul _ hu c, Canonical.smul hd hJ hf c⟩ }
  have hs : ∀ f ∈ S, ∃ p, 0 ≤ f p := by
    rintro f ⟨u,hu,hf⟩
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
    exact ⟨p, canonical_minimum hd hJ hu hf p (fun x => hp (mem_univ x))⟩
  obtain ⟨μ, hμ, h⟩ := exists_annihilator S hs
  exact ⟨μ, hμ, fun u f hu hf hc =>
    h ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace f⟩ ⟨u,hu,hc⟩⟩

/-- Under this single normalization the log-volume derivative agrees with the
geometric trace in all directions, with no residual constant. -/
theorem exists_linearizing_measure (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 u →
        ∃ (V : ℝ → M → ℝ) (f : M → ℝ), VolumePath n hω u V ∧ Canonical n hω u f ∧
          Continuous f ∧ (∫ q, f q ∂μ) = 0 ∧ ∀ p, HasDerivAt
            (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (f p) 0 := by
  obtain ⟨μ,hμ,h⟩ := exists_invariant hd hJ hω
  refine ⟨μ,hμ,?_⟩
  intro u hu
  obtain ⟨V,f,hV,hc,hf,hD⟩ := exists_normalized_deriv (μ:=μ) hd hJ hω hu
  have hz := h _ _ (hu.of_le (by decide)) hf hc
  refine ⟨V,f,hV,hc,hf,hz,?_⟩
  simpa only [hz, sub_zero] using hD

end MAKH.CTW
