module

public import MAKH.CTWRealBound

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
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- The derivative with the point evaluation subtracted has zero kernel
and attains every smooth datum at a smooth potential. -/
theorem normalized_smooth_range (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1) (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x))) (p₀ : M) :
    let m := (ContinuousMap.evalCLM ℝ p₀).comp (ev.comp ι)
    let N := L - m.smulRight (1:Y)
    (∀ x, N x = 0 → x = 0) ∧
    ∀ y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) →
      ∃ x, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) ∧ N x = y := by
  intro m N
  constructor
  · intro x hx
    have hL : L x = m x • (1:Y) := sub_eq_zero.mp hx
    have hk (p : M) : ev (L x) p = m x := by
      rw [hL, map_smul, ContinuousMap.smul_apply, he,smul_eq_mul,mul_one]
    have hz := constant_range_zero hd hJ (hu x) (hc x) hk
    have h0 : m x = 0 := (hk p₀).symm.trans (congrFun hz _)
    have hker : Canonical n hw (ev (ι x)) 0 := hz ▸ hc x
    obtain ⟨c,hc'⟩ := (kernel_iff_constant hd hJ hw (hu x)).mp hker
    apply hi
    apply hev
    rw [map_zero,map_zero]
    exact ContinuousMap.ext fun p ↦ (hc' p).trans ((hc' p₀).symm.trans h0)
  intro y hy
  obtain ⟨v,c,hv⟩ := nonhom hd hJ hw _ hy
  let k := v p₀ - c
  let u : C^∞⟮I₀,M; ℝ⟯ := ⟨(⇑v - fun _ ↦ k),v.contMDiff.sub contMDiff_const⟩
  obtain ⟨x,hx⟩ := hinc u
  have hx' : (ev (ι x) : M → ℝ) = ⇑u := funext hx
  have hm : m x = c := by
    change ev (ι x) p₀ = c
    rw [hx]
    change v p₀ - (v p₀ - c) = c
    abel
  have hu' : Canonical n hw u (fun p ↦ ev y p + c) := by
    have ht := Canonical.sub hd hJ (v.contMDiff.of_le (by simp))
      (contMDiff_const (c := k)) hv (canonical_constant hd hJ hw k)
    rw [sub_zero] at ht
    exact ht
  have ht := hc x
  rw [hx'] at ht
  have hh := (exists_unique_canonical hd hJ hw u).unique ht hu'
  refine ⟨x, by rw [hx']; exact u.contMDiff, hev ?_⟩
  change ev (L x - m x • (1:Y)) = _
  rw [map_sub, map_smul,hm]
  ext p
  rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,he,smul_eq_mul,mul_one,
    congrFun hh p,add_sub_cancel_right]

end MAKH.CTW
