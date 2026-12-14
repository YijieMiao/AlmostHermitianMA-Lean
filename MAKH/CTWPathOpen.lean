module

public import MAKH.CTWPathResidual

@[expose] public section

/-!
# Openness and the smooth endpoint of the continuity method

A Banach formulation uses one additive scalar obtained from a single
point evaluation. The shifted inhomogeneous equation is a separate
analytic requirement, as are the mixed-volume bound, regularity
improvement and positive-order a priori bounds.
-/

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

/-- Range condition for the canonical operator minus a strictly
positive scalar, with no restriction on the mean of the source. -/
def ShiftRange (n : ℕ) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ g : Y, ∃ z : X,
    Canonical n hw (ev (ι z)) (ev (g + s • ι z))

/-- A neighborhood of arbitrary Banach data, not only the prescribed
one-dimensional curve, has a relative solution with a scalar constant. -/
theorem relative_open (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (ev (ι z)))
    (hW : MixedVolume n hw ev ι) (hr : ShiftRange n hw ev ι) :
    ∀ᶠ g in 𝓝 (0:Y), ∃ (z : X) (c : ℝ), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev g p + c) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  let p₀ := Classical.arbitrary M
  let m : X →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ p₀).comp (ev.comp ι)
  have hm (z : X) (c : ℝ) (h : ∀ p, ev (ι z) p = c) : m z = c := h p₀
  obtain ⟨A,L,h₀,hdA,hc,hA⟩ := residual_of_mixed hd hJ hw ev ι hev he hmul hW m
  obtain ⟨s,hs,hr⟩ := hr
  have hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y) := by
    intro g
    obtain ⟨z,hz⟩ := hr g
    have heq : L z = g + s • ι z :=
      hev (ContinuousMap.ext fun p ↦ congrFun
        ((exists_unique_canonical hd hJ hw _).unique (hc z) hz) p)
    exact ⟨z,show L z - s • ι z = g by rw [heq,add_sub_cancel_right]⟩
  have hopen := open_of_shift hd hJ ev ι L m 1 hev hi hk hu hc hm he hs hsur hdA
  rw [h₀] at hopen
  rw [← hopen]
  exact eventually_map.mpr (hA.mono fun z hz ↦ ⟨z,m z,hz⟩)

/-- Smooth bootstrapping along (6.1) for the C³ solutions produced by
the Banach-space step. -/
def PathRegularity (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 φ →
    solution n hw hw φ (fun p ↦ (t:ℝ)*F p) b → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ

/-- Openness on the exact CTW path, with all remaining analytic
requirements explicit. The shift and mixed volumes are needed only
at backgrounds actually obtained by solving this path. -/
theorem path_open (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (ev (ι z)))
    (hf : ∃ y, ∀ p, ev y p = F p)
    (hr : ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ)
      (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
      (hs : solution n hw hw φ (fun p ↦ (t:ℝ)*F p) b),
      let hΩ := solution_background hJ hw hw hφ hs
      MixedVolume n hΩ ev ι ∧ ShiftRange n hΩ ev ι)
    (hboot : PathRegularity n hw F) :
    IsOpen (Parameters n hw F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨φ,b,hφ,hs⟩
  obtain ⟨y,hy⟩ := hf
  let hΩ := solution_background hJ hw hw hφ hs
  obtain ⟨hW,hshift⟩ := hr t φ b hφ hs
  have ho := relative_open hd hJ hΩ ev ι hev he hmul hi hk
    (fun z ↦ (hu z).of_le (by norm_num)) hW hshift
  have ht : Tendsto (fun r : Icc (0:ℝ) 1 ↦ ((r:ℝ)-t) • y) (𝓝 t) (𝓝 0) := by
    simpa using (((continuous_subtype_val.tendsto t).sub_const (t:ℝ)).smul_const y)
  filter_upwards [ht.eventually ho] with r hr
  obtain ⟨z,c,hz⟩ := hr
  obtain ⟨u,hu',hs'⟩ := relative_step hd hJ hw (t:ℝ) (r:ℝ) hφ hs (hu z) (c := c) (by
    intro _Ω _hΩ p
    have heq : ev (((r:ℝ)-t) • y) p = ((r:ℝ)-t) * F p := by rw [map_smul,← hy]; rfl
    exact (hz p).trans (by rw [heq]))
  exact ⟨u,b+c,hboot r _ _ hu' hs',hs'⟩

/-- Two-background existence and uniqueness from the analytic inputs
on the one-background equations. The family of solutions, openness,
closedness and the endpoint are all derived here. -/
theorem existence_of_estimates (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (ev (ι z)))
    (hr : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      MixedVolume n hΩ ev ι ∧ ShiftRange n hΩ ev ι)
    (ha : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
      (∃ y, ∀ p, ev y p = f p) ∧ PathRegularity n hw f ∧ PathBounds n hw f)
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  apply two_background hd hJ hw hχ hF
  intro f hf
  obtain ⟨hy,hboot,hD⟩ := ha f hf
  exact endpoint_of_open hd hJ hw hf.continuous hD
    (path_open hd hJ hw ev ι hev he hmul hi hk hu hy
      (fun _ _ _ hφ hs ↦ hr _ (solution_background hJ hw hw hφ hs)) hboot)

end MAKH.CTW
