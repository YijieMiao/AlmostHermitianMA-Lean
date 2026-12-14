module

public import MAKH.CTWSolveLaw
public import MAKH.CTWSolveFredholm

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


omit [CompleteSpace X] [CompleteSpace Y] in
/-- Injectivity for the negative zeroth-order perturbation, obtained directly
from the minimum principle for the volume linearization. -/
theorem shift_injective (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    {s : ℝ} (hs : 0 < s) :
    Function.Injective (L - s • ι : X →L[ℝ] Y) := by
  suffices ∀ x, (L - s • ι : X →L[ℝ] Y) x = 0 → x = 0 by
    intro x z h
    exact sub_eq_zero.mp (this (x-z) (by rw [map_sub,h,sub_self]))
  intro x hx
  have hx' : L x = s • ι x := sub_eq_zero.mp hx
  have he (p : M) : ev (L x) p = s * ev (ι x) p := by rw [hx', map_smul]; rfl
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty (ev (ι x)).continuous.continuousOn
  have h := canonical_minimum hd hJ (hu x) (hc x) p (fun q => hp (mem_univ q))
  have hn : ∀ q, 0 ≤ ev (L x) q := by
    intro q
    rw [he p] at h
    rw [he q]
    exact h.trans (mul_le_mul_of_nonneg_left (hp (mem_univ q)) hs.le)
  have hz : ev (L x) = 0 :=
    ContinuousMap.ext fun q => congrFun (nonnegative_range_zero hd hJ (hu x) (hc x) hn) q
  have hL : L x = 0 := hev (hz.trans (map_zero ev).symm)
  exact hi ((smul_eq_zero.mp (hx'.symm.trans hL)).resolve_left hs.ne' |>.trans (map_zero ι).symm)

/-- The shifted equation is the only PDE solvability input here. In particular
the unshifted range condition and index zero need not be assumed. -/
theorem inverse_of_shift (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c) (he : ∀ p, ev e p = 1)
    {s : ℝ} (hs : 0 < s) (hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y)) :
    ∃ V : X ≃L[ℝ] Y, ∀ x, V x = L x - m x • e := by
  let N := L - m.smulRight e
  let P := s • ι - m.smulRight e
  have hp : IsCompactOperator P :=
    (hk.smul s).sub ((isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℝ e)).comp_clm m)
  have hb : Function.Bijective (N-P : X →L[ℝ] Y) := by
    rw [show N-P = L - s • ι by dsimp [N,P]; abel]
    exact ⟨shift_injective hd hJ ev ι L hev hi hu hc hs, hsur⟩
  refine compact_correction N P hp hb ?_
  intro x hx
  have hx' : L x = m x • e := sub_eq_zero.mp hx
  have he' (p : M) : ev (L x) p = m x := by
    rw [hx', map_smul]
    change m x * ev e p = m x
    rw [he, mul_one]
  have hz := constant_range_zero hd hJ (hu x) (hc x) he'
  have h0 : m x = 0 := (he' (Classical.arbitrary M)).symm.trans (congrFun hz _)
  have hker : Canonical n hw (ev (ι x)) 0 := hz ▸ hc x
  obtain ⟨c,hc'⟩ := (kernel_iff_constant hd hJ hw (hu x)).mp hker
  apply hi
  apply hev
  rw [map_zero, map_zero]
  exact ContinuousMap.ext fun p => (hc' p).trans ((hm _ _ hc').symm.trans h0)

/-- Local openness for a map with the geometric derivative and one
normalizing term. Strict differentiability is required in the Banach norms. -/
theorem open_of_shift (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (hev : Function.Injective ev) (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hm : ∀ x c, (∀ p, ev (ι x) p = c) → m x = c) (he : ∀ p, ev e p = 1)
    {s : ℝ} (hs : 0 < s) (hsur : Function.Surjective (L - s • ι : X →L[ℝ] Y))
    {φ : X → Y} {a : X} (hφ : HasStrictFDerivAt φ (L - m.smulRight e) a) :
    Filter.map φ (𝓝 a) = 𝓝 (φ a) := by
  obtain ⟨V,hV⟩ := inverse_of_shift hd hJ ev ι L m e hev hi hk hu hc hm he hs hsur
  have h : L - m.smulRight e = V.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => (hV x).symm
  rw [h] at hφ
  exact hφ.map_nhds_eq_of_equiv

end MAKH.CTW
