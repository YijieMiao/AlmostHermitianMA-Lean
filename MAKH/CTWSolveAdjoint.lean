module

public import MAKH.CTWSolveLaw

@[expose] public section
noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped CompactlySupported Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f ζ g : M → ℝ}


variable [CompactSpace M] [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- For arbitrary probability data ν, solve the inhomogeneous adjoint equation
`(s - L*) μ = s ν` weakly on the actual manifold. Neither an adjoint
density nor the negative-shift Schauder theorem is needed. -/
theorem solve_adjoint (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (ν : Measure M) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hω u f →
        (∫ p, s * u p - f p ∂μ) = s * ∫ p, u p ∂ν := by
  have hmul (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u) (c : ℝ) :
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (c • u) := by
    have hh : ContDiff ℝ 2 (fun r : ℝ => c * r) := contDiff_const.mul contDiff_id
    exact hh.contMDiff.comp hu
  have hi (u : M → ℝ) (hu : Continuous u) : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S : Submodule ℝ C_c(M, ℝ) :=
    { carrier := {g | ∃ u f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u ∧
        Canonical n hω u f ∧ ∀ p, g p = s * (∫ q, u q ∂ν) - (s * u p - f p)}
      zero_mem' := ⟨fun _ => 0, 0, contMDiff_const, canonical_constant hd hJ hω 0,
        fun p => by simp⟩
      add_mem' := by
        rintro a b ⟨u,f,hu,hf,ha⟩ ⟨v,g,hv,hg,hb⟩
        refine ⟨u + v, f + g, hu.add hv, ?_, ?_⟩
        · have h := Canonical.sub hd hJ hu (hmul _ hv (-1 : ℝ)) hf
            (Canonical.smul hd hJ hg (-1))
          simpa only [neg_smul, one_smul, sub_neg_eq_add] using h
        intro p
        change a p + b p = _
        simp only [ha,hb,Pi.add_apply,integral_add (hi _ hu.continuous) (hi _ hv.continuous)]
        ring
      smul_mem' := by
        rintro c a ⟨u,f,hu,hf,ha⟩
        refine ⟨c • u,c • f, hmul _ hu c, Canonical.smul hd hJ hf c,?_⟩
        intro p
        change c * a p = _
        simp only [ha,Pi.smul_apply,smul_eq_mul,integral_const_mul]
        ring }
  have hS : ∀ a ∈ S, ∃ p, 0 ≤ a p := by
    rintro a ⟨u,f,hu,hf,ha⟩
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
    have h0 := canonical_minimum hd hJ hu hf p (fun x => hp (mem_univ x))
    have h : u p ≤ ∫ q, u q ∂ν := by
      simpa using integral_mono (integrable_const (u p)) (hi _ hu.continuous)
        (fun x => hp (mem_univ x))
    refine ⟨p,?_⟩
    rw [ha, sub_nonneg]
    exact (sub_le_self _ h0).trans (mul_le_mul_of_nonneg_left h hs)
  obtain ⟨μ,hμ,h⟩ := exists_annihilator S hS
  refine ⟨μ,hμ,?_⟩
  intro u f hu hf hc
  have hg : Continuous (fun p => s * u p - f p) := (continuous_const.mul hu.continuous).sub hf
  let a : C_c(M, ℝ) :=
    ⟨⟨fun p => s * (∫ q, u q ∂ν) - (s * u p - f p), continuous_const.sub hg⟩,
      HasCompactSupport.of_compactSpace _⟩
  have he : (∫ p, s * (∫ q, u q ∂ν) - (s * u p - f p) ∂μ) = 0 :=
    h a ⟨u,f,hu,hc,fun _ => rfl⟩
  rw [integral_sub (integrable_const _) (hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),integral_const,probReal_univ,one_smul] at he
  exact (sub_eq_zero.mp he).symm

end MAKH.CTW
