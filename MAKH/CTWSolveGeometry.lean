module

public import MAKH.CTWSolveLinear
public import MAKH.LeviPullback
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

@[expose] public section
noncomputable section

open FiberBundle TauCeti.Manifold Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace MAKH.CTW

open Intrinsic Strong Chart AH MAKH.Riemannian

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


/-- The scalar Hessian used in the volume operator is the Riemannian Hessian
on the diagonal, with coordinate connection the pullback metric's connection. -/
theorem hessian_in_chart {u : M → ℝ} {p : M} (hu : ContMDiffAt I₀ 𝓘(ℝ) 2 u p)
    (V : TangentSpace I₀ p) :
    hessian I₀ u p V V = realHessian (christoffel (chartMetric p) (chartAt E p p))
      (localPotential E u p) (chartAt E p p) V V := by
  let X := FiberBundle.extend (E := (TangentSpace I₀ : M → Type _)) E V
  have hX : ContMDiffAt I₀ (𝓘(ℝ,E)).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle I₀ M)) p :=
    contMDiffAt_extend _ _ _
  have hX' := hX.mdifferentiableAt one_ne_zero
  have hV : X p = V := extend_apply_self _ _
  have he := hessian_apply_eq_mvfderiv_sub p hu X X hX'
  have hc := leviHessian_chartMetric hu hX' hX
  rw [← hV, he]
  exact hc

/-- At each point the same tangent vector represents the drift for every
test function. The given Riemannian metric must be that of the positive
form at which the equation is linearized. -/
theorem exists_trace_drift (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ B : ∀ p : M, TangentSpace I₀ p, ∀ u f : M → ℝ,
      ContMDiff I₀ 𝓘(ℝ) 2 u → Canonical n hw u f →
        ∀ p, 2 * f p = laplaceBeltrami I₀ u p + ⟪mgradient I₀ u p,B p⟫_ℝ := by
  have ex (p : M) : ∃ V : TangentSpace I₀ p, ∀ u f : M → ℝ,
      ContMDiff I₀ 𝓘(ℝ) 2 u → Canonical n hw u f →
        2 * f p = laplaceBeltrami I₀ u p + ⟪mgradient I₀ u p,V⟫_ℝ := by
    let j := inFrame J p
    let z := chartAt E p p
    let G := christoffel (chartMetric p) z
    have hj : ∀ X, j z (j z X) = -X := frame_square hJ p (mem_extChartAt_target p)
    obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hw p)
      (center_type hw p) (center_positive hw p)
    obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
      (frameJ_orthogonal _ hj _ (center_skew hw p) T hT) hd
    let A : E ≃ₗᵢ[ℝ] TangentSpace I₀ p :=
      { toLinearEquiv := T.toLinearEquiv
        norm_map' := by
          intro X
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg]
          exact hT X X }
    let v (i : Fin n) := T (e (.inl i))
    let d := ∑ i : Fin n, drift G j z (v i)
    refine ⟨d,?_⟩
    intro u f hu hf
    have h0 := logVariation_iff_trace _ hj (atCenter ωg p) _ (center_skew hw p)
      (center_type hw p) (center_positive hw p) (direction_skew _ _ _)
      (direction_type (localPotential E u p) hj) T hT e hb (f p)
    have hf' := h0.mp (hf p)
    simp only [direction_apply] at hf'
    have hg' : ∀ X Y, G X Y = G Y X :=
      (chartMetric_isChartMetric p).christoffel_symm (mem_extChartAt_target p)
    have hu' : ContDiffAt ℝ 2 (localPotential E u p) z := scalar_contDiff_coordinates (hu p)
    have ht := trace_projection hg' hj hu' (frame_differentiable hJ p) v
    have hm : laplaceBeltrami I₀ u p =
        ∑ i : Fin n, (realHessian G (localPotential E u p) z (v i) (v i) +
          realHessian G (localPotential E u p) z (j z (v i)) (j z (v i))) := by
      rw [laplaceBeltrami_eq_sum_hessian I₀ u p (e.map A), Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hessian_in_chart (hu p), hessian_in_chart (hu p)]
      have he : ((e.map A) (.inr i) : E) = j z (v i) := by
        change T (e (.inr i)) = _
        rw [hb, frameJ_apply]
      rw [he]
      rfl
    rw [hf', ht, ← hm, inner_mgradient, scalar_derivative_coordinates
      ((hu p).mdifferentiableAt (by decide)),map_smul,smul_eq_mul]
    change 2 * (_ / 2 + 2⁻¹ * fderiv ℝ (localPotential E u p) z d) =
      _ + fderiv ℝ (localPotential E u p) z d
    ring
  choose B h using ex
  exact ⟨B,fun u f hu hf p => h p u f hu hf⟩

end MAKH.CTW
