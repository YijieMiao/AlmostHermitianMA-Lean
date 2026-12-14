module

public import MAKH.CTWContinueOperators
public import MAKH.CTWContinueAtlas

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

/-- Only localized ordinary constant-direction partial derivatives of
orders one and two are required as bounded maps. No boundedness condition
on the almost complex Hessian or on the determinant is needed. -/
theorem mixed_of_partials (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hpart : ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (ev (ι x)) p
      (∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
        ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b)) :
    MixedVolume n hw ev ι := by
  apply mixed_of_local hd hJ hw ev ι he hmul hu hinc
  intro p
  obtain ⟨U,hU,h₁,h₂⟩ := hpart p
  obtain ⟨V,hV,hs,ha⟩ := local_algebra ev ι hinc p
  let C := chartAt E p
  let j := inFrame J p
  let w := inFrameForm ωg p
  let u := fun x ↦ localPotential E (ev (ι x)) p
  have hj : ContDiffOn ℝ ∞ j C.target := by simpa [j,C,mfld_simps] using hJ.1 p
  have hw' : ContDiffOn ℝ ∞ w C.target := by simpa [w,C,mfld_simps] using hw.1 p
  have hD := dc_entry ev hmul p (U ∩ V) (inter_subset_right.trans hs)
    (fun f hf ↦ by
      obtain ⟨y,hy⟩ := ha f hf
      exact ⟨y,fun q hq ↦ hy _ hq.2⟩) u
    (fun x ↦ potential_smoothOn (hu x) p (Subset.refl _))
    (fun a ↦ by
      obtain ⟨T,hT⟩ := h₁ a
      exact ⟨T,fun x q hq ↦ hT x q hq.1⟩)
    (fun a b ↦ by
      obtain ⟨T,hT⟩ := h₂ a b
      exact ⟨T,fun x q hq ↦ hT x q hq.1⟩) j hj
  refine ⟨U ∩ V,inter_mem hU hV,fun a b ↦ ?_⟩
  have hA := contDiffOn_const (𝕜 := ℝ) (s := C.target) (n := ∞) (c := a)
  have hB := contDiffOn_const (𝕜 := ℝ) (s := C.target) (n := ∞) (c := b)
  obtain ⟨y,hy⟩ := ha _ ((hw'.clm_apply hA).clm_apply hB)
  obtain ⟨P,hP⟩ := hD _ _ hA hB
  obtain ⟨Q,hQ⟩ := hD _ _ hB hA
  obtain ⟨R,hR⟩ := hD _ _ (hj.clm_apply hA) (hj.clm_apply hB)
  obtain ⟨S,hS⟩ := hD _ _ (hj.clm_apply hB) (hj.clm_apply hA)
  let D := (4 : ℝ)⁻¹ • (P - Q + (R - S))
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ X).smulRight y +
    D.comp (ContinuousLinearMap.snd ℝ ℝ X), fun x q hq ↦ ?_⟩
  change ev ((1:ℝ) • y + (4 : ℝ)⁻¹ • (P x - Q x + (R x - S x))) q = _
  simp only [one_smul,map_add,map_smul,map_sub,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,hy q hq.2,hP x q hq,hQ x q hq,hR x q hq,hS x q hq,
    localForm_apply,complexHessian,type11,ddc,w,u,j]
  ring

end MAKH.CTW
