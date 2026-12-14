module

public import MAKH.CTWContinueLocal
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [T2Space M]

/-- Smooth volume coordinates and a partition of unity convert local
bounded affine entries of the second order operator into the global
mixed volume. The cover, weights and their normalization are derived. -/
theorem mixed_of_local (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hloc : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ u v : E, ∃ B : ℝ × X →L[ℝ] Y, ∀ z : X, ∀ q ∈ U,
      ev (B (1,z)) q = localForm (inFrame J p) (inFrameForm ωg p)
        (localPotential E (ev (ι z)) p) (chartAt E p q) u v) :
    MixedVolume n hw ev ι := by
  classical
  choose L hL using local_volume_coordinate hd hJ hw
  choose U hU hB using hloc
  let D (p q : M) := L p (realWedge (inFrameForm ωg p (chartAt E p q)) (form_skew hw _ _) ^ n)
  have hD (p : M) : ∀ᶠ q in 𝓝 p, D p q ≠ 0 :=
    ((hL p).2 p (mem_chart_source E p)).continuousAt.eventually_ne (hL p).1
  have hw' (p : M) : {q | q ∈ U p ∧ q ∈ (chartAt E p).source ∧ D p q ≠ 0} ∈ 𝓝 p :=
    inter_mem (hU p) (inter_mem ((chartAt E p).open_source.mem_nhds (mem_chart_source E p)) (hD p))
  choose W hsub ho hx using fun p ↦ mem_nhds_iff.mp (hw' p)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hx x⟩)
  have hcov : univ ⊆ ⋃ i : ↥t, W i := by
    intro x h
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht h)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₀ isClosed_univ
    (fun i : ↥t ↦ W i) (fun i ↦ ho _) hcov
  have hcoef (i : ↥t) : ContMDiff I₀ 𝓘(ℝ) ∞ (fun q ↦ ρ i q / D i q) := by
    intro q
    by_cases h : q ∈ tsupport (ρ i)
    · obtain ⟨_,hq,hn⟩ := hsub i (hρ i h)
      exact ((ρ i).contMDiff q).div₀ ((hL i).2 q hq) hn
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with r hr
    rw [show ρ i r = 0 from hr,zero_div]
  choose c hc using fun i ↦ hinc ⟨_,hcoef i⟩
  have hc' (i : ↥t) (q : M) : ev (ι (c i)) q = ρ i q / D i q := hc i q
  have hm (i : ↥t) (q : M) (h : ev (ι (c i)) q ≠ 0) : q ∈ W i := by
    rw [hc'] at h
    exact hρ i (subset_tsupport _ (left_ne_zero_of_mul
      (by rwa [← div_eq_mul_inv] : ρ i q * (D i q)⁻¹ ≠ 0)))
  refine mixed_of_atlas hd hJ hw ev ι he hmul hu
    (fun i : ↥t ↦ (i : M)) (fun i ↦ ι (c i)) (fun i ↦ L i)
    (fun i q h ↦ (hsub i (hm i q h)).2.1) ?_ ?_
  · intro q
    have hsum : (∑ i : ↥t, ρ i q) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ q)
    refine Eq.trans ?_ hsum
    apply Finset.sum_congr rfl
    intro i _
    change ev (ι (c i)) q * D i q = ρ i q
    rw [hc']
    by_cases h : ρ i q = 0
    · rw [h,zero_div,zero_mul]
    exact div_mul_cancel₀ _ (hsub i (hρ i (subset_tsupport _ h))).2.2
  · intro i u v
    obtain ⟨B,hb⟩ := hB i u v
    exact ⟨B,fun z q h ↦ hb z q (hsub i (hm i q h)).1⟩

end MAKH.CTW
