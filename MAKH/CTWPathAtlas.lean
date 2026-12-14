module

public import MAKH.CTWPathOpen

@[expose] public section

/-!
# From bounded localized second derivatives to mixed volumes

Expand the exterior power in a basis of the real coordinate space.
The Banach algebra product gives a bounded multilinear realization by
induction, with no assumption about the nonlinear determinant map.
-/

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- Local multilinear extension from bounded affine coefficient maps. -/
theorem local_mixed_power (ev : Y →L[ℝ] C(M,ℝ))
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (U : Set M) (A : X → M → Tensor E)
    (ha : ∀ z p u v, A z p u v = -A z p v u)
    (hb : ∀ u v, ∃ B : ℝ × X →L[ℝ] Y,
      ∀ z : X, ∀ p ∈ U, ev (B (1,z)) p = A z p u v)
    (k : ℕ) (L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ) :
    ∃ W : (ℝ × X) [×k]→L[ℝ] Y, ∀ z : X, ∀ p ∈ U,
      ev (W (fun _ ↦ (1,z))) p = L (realWedge (A z p) (ha z p) ^ k) := by
  induction k generalizing L with
  | zero =>
    refine ⟨(continuousMultilinearCurryFin0 ℝ (ℝ × X) Y).symm (L 1 • (1:Y)),fun z p _ ↦ ?_⟩
    change ev (L 1 • (1:Y)) p = _
    rw [map_smul,pow_zero]
    change L 1 * ev 1 p = _
    rw [he,mul_one]
  | succ k ih =>
    let d := finrank ℝ E
    let b := finBasis ℝ E
    let C := fun i j ↦ ExteriorAlgebra.ι ℝ (b.coord i) * ExteriorAlgebra.ι ℝ (b.coord j)
    choose B hB using fun i j : Fin d ↦ hb (b i) (b j)
    choose T hT using fun i j : Fin d ↦ ih (L.comp (LinearMap.mulRight ℝ (C i j)))
    let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ ℝ × X) Y Y
    let W := fun i j ↦ (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k+1) ↦ ℝ × X) Y).symm
      (((P.flip (T i j)).comp (ContinuousLinearMap.mul ℝ Y)).comp ((2:ℝ)⁻¹ • B i j))
    refine ⟨∑ i, ∑ j, W i j,fun z p hp ↦ ?_⟩
    rw [pow_succ]
    conv => rhs; arg 2; rhs; rw [realWedge_expansion b]
    simp only [_root_.sum_apply,map_sum,ContinuousMap.sum_apply,
      Finset.mul_sum,mul_smul_comm,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ev (((2:ℝ)⁻¹ • B i j (1,z)) * T i j (fun _ ↦ (1,z))) p = _
    rw [hmul,map_smul,hT i j z p hp]
    change ((2:ℝ)⁻¹ * ev (B i j (1,z)) p) *
      L (realWedge (A z p) (ha z p) ^ k * C i j) = _
    rw [hB i j z p hp,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

/-- The weights incorporate the inverse reference density. Only the
individual scalar coefficients of the second order operator must act
boundedly on each localized piece. -/
theorem mixed_of_atlas (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (ev (ι z)))
    {I : Type*} [Fintype I] (p : I → M) (c : I → Y)
    (L : I → ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ)
    (hs : ∀ i q, ev (c i) q ≠ 0 → q ∈ (chartAt E (p i)).source)
    (hc : ∀ q, ∑ i, ev (c i) q * L i
        (realWedge (inFrameForm ωg (p i) (chartAt E (p i) q)) (form_skew hw _ _) ^ n) = 1)
    (hb : ∀ i u v, ∃ B : ℝ × X →L[ℝ] Y, ∀ z : X, ∀ q, ev (c i) q ≠ 0 →
      ev (B (1,z)) q = localForm (inFrame J (p i)) (inFrameForm ωg (p i))
        (localPotential E (ev (ι z)) (p i)) (chartAt E (p i) q) u v) :
    MixedVolume n hw ev ι := by
  let A := fun i z q ↦ localForm (inFrame J (p i)) (inFrameForm ωg (p i))
        (localPotential E (ev (ι z)) (p i)) (chartAt E (p i) q)
  have ha (i : I) (z : X) (q : M) (u v : E) : A i z q u v = - A i z q v u :=
    localForm_skew (form_skew hw _ _) _ _
  choose W hW using fun i ↦ local_mixed_power ev he hmul {q | ev (c i) q ≠ 0}
    (A i) (ha i) (hb i) n (L i)
  let T := fun i ↦ (ContinuousLinearMap.mul ℝ Y (c i)).compContinuousMultilinearMap (W i)
  refine ⟨∑ i, T i, fun z q ↦ ?_⟩
  obtain ⟨V,hV⟩ := (exists_unique_volumePath hd hJ hw (ev (ι z))).exists
  have hcongr (B C : Tensor E) (hB : ∀ u v, B u v = - B v u)
      (hC : ∀ u v, C u v = - C v u) (heq : B = C) :
      realWedge B hB ^ n = realWedge C hC ^ n := by subst B; rfl
  have h : ev ((∑ i, T i) (fun _ ↦ (1,z))) q = V 1 q := by
    rw [_root_.sum_apply,map_sum,ContinuousMap.sum_apply]
    conv => rhs; rw [← mul_one (V 1 q)]; rhs; rw [← hc q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ev (c i * W i (fun _ ↦ (1,z))) q = _
    rw [hmul]
    by_cases hq : ev (c i) q = 0
    · simp [hq]
    rw [hW i z q hq]
    have ht : extChartAt 𝓘(ℝ,E) (p i) q ∈ (extChartAt 𝓘(ℝ,E) (p i)).target :=
      (extChartAt 𝓘(ℝ,E) (p i)).map_source (by simpa [mfld_simps] using hs i q hq)
    have hl := volumePath_chart hJ (hu z) hV (p i) ht 1
    rw [(extChartAt 𝓘(ℝ,E) (p i)).left_inv (by simpa [mfld_simps] using hs i q hq)] at hl
    have heq : realWedge (A i z q) (ha i z q) ^ n =
        V 1 q • realWedge (inFrameForm ωg (p i) (chartAt E (p i) q)) (form_skew hw _ _) ^ n := by
      refine Eq.trans (hcongr _ _ _ _ ?_) hl
      ext u v
      simp only [A,localForm_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,one_mul,direction_apply]
      rfl
    rw [heq,map_smul,smul_eq_mul,mul_left_comm]
  rw [h]
  refine Eq.trans (hcongr _ _ _ _ ?_) (hV 1 q)
  ext u v
  simp only [potentialForm_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,one_mul,direction_apply]

end MAKH.CTW
