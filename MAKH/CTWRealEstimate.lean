module

public import MAKH.CTWRealLinear

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- The smooth right inverse is bounded using the unshifted estimate
on smooth test functions only. Compactness into continuous functions
comes from differentiability and Banach–Steinhaus. -/
theorem smooth_inverse_bound (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1) (hi : Function.Injective ι)
    (hu : ∀ z, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x))) (p₀ : M)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) →
      Canonical n hw (ev (ι x)) (ev y) → ‖x‖ ≤ K * (‖y‖ + ‖ev (ι x)‖)) :
    let m := (ContinuousMap.evalCLM ℝ p₀).comp (ev.comp ι)
    let N := L - m.smulRight (1:Y)
    ∃ C : ℝ, 0 < C ∧ ∀ y, ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) →
      ∃ x, ContMDiff I₀ 𝓘(ℝ) ∞ (ev (ι x)) ∧ N x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  intro m N
  obtain ⟨h0,hr⟩ := normalized_smooth_range hd hJ hw ev ι L hev he hi hu hinc hc p₀
  let T := ev.comp ι
  let P := fun x ↦ ContMDiff I₀ 𝓘(ℝ) ∞ (T x)
  have hsub (x z : X) (hx : P x) (hz : P z) : P (x-z) := by
    unfold P
    rw [map_sub]
    exact hx.sub hz
  have hsm (r : ℝ) (x : X) (hx : P x) : P (r • x) := by
    unfold P
    rw [map_smul]
    exact (contMDiff_const (c := r)).mul hx
  have hT : IsCompactOperator T :=
    compact_of_interpolation (ContinuousLinearMap.id ℝ C(M,ℝ)) T
      (unit_equicontinuous T (fun x ↦ (hu x).of_le (by norm_num)))
      (fun ε hε ↦ ⟨1,zero_lt_one,fun x ↦ by
        rw [one_mul,ContinuousLinearMap.id_apply]
        exact le_add_of_nonneg_left (by positivity)⟩)
  obtain ⟨K,hK,h⟩ := hest
  have hb (x : X) (hx : P x) :
      ‖x‖ ≤ K * (1 + ‖(1:Y)‖) * (‖N x‖ + ‖T x‖) := by
    have hm : ‖m x‖ ≤ ‖T x‖ := (T x).norm_coe_le_norm p₀
    have heq : N x + m x • (1:Y) = L x := sub_add_cancel _ _
    have hl := norm_add_le (N x) (m x • (1:Y))
    rw [heq,norm_smul] at hl
    rw [mul_assoc]
    refine (h x (L x) hx (hc x)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    change ‖L x‖ + ‖T x‖ ≤ _
    linarith only [hl,mul_le_mul_of_nonneg_right hm (norm_nonneg (1:Y)),
      show 0 ≤ ‖(1:Y)‖ * ‖N x‖ by positivity]
  obtain ⟨C,hC,hb'⟩ := remove_compact_term P hsub hsm N T hT h0
    ⟨K*(1+‖(1:Y)‖),by positivity,hb⟩
  refine ⟨C,hC,fun y hy ↦ ?_⟩
  obtain ⟨x,hx,heq⟩ := hr y hy
  exact ⟨x,hx,heq,by rw [← heq]; exact hb' x hx⟩

end MAKH.CTW
