module

public import MAKH.CTWDirection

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
  {hw : IsPositiveForm J ωg} {η f ζ g : M → ℝ}

private theorem canonical_trace_at (hJ : IsComplexField J) (p : M)
    (T : E ≃L[ℝ] E)
    (hT : ∀ X Y, atCenter ωg p (T X) (inFrame J p (chartAt E p p) (T Y)) = inner ℝ X Y)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, e (.inr i) = frameJ T (inFrame J p (chartAt E p p)) (e (.inl i))) :
    LogVariation n (atCenter ωg p)
      (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
      (center_skew hw p) (direction_skew _ _ _) (f p) ↔
      f p = ∑ i : Fin n, complexHessian (inFrame J p) (localPotential E η p)
        (chartAt E p p) (T (e (.inl i))) (inFrame J p (chartAt E p p) (T (e (.inl i)))) := by
  have hj := frame_square hJ p (mem_extChartAt_target p)
  have hh := logVariation_iff_trace _ hj (atCenter ωg p) _ (center_skew hw p)
    (center_type hw p) (center_positive hw p) (direction_skew _ _ _) (direction_type (localPotential E η p) hj) T hT e he (f p)
  simp only [direction_apply] at hh
  exact hh

theorem Canonical.sub (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 ζ)
    (hc : Canonical n hw η f) (hc' : Canonical n hw ζ g) :
    Canonical n hw (η - ζ) (f - g) := by
  intro p
  have hj := frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hw p)
    (center_type hw p) (center_positive hw p)
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj _ (center_skew hw p) T hT) hd
  apply (canonical_trace_at (hw:=hw) hJ p T hT e hb).mpr
  rw [Pi.sub_apply,(canonical_trace_at (hw:=hw) hJ p T hT e hb).mp (hc p),
    (canonical_trace_at (hw:=hw) hJ p T hT e hb).mp (hc' p),← Finset.sum_sub_distrib]
  have h (u : M → ℝ) (hcu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 u) :=
    (chartAt E p).open_target.contDiffOn_iff.mp (potential_smoothOn hcu p (Subset.refl _))
      ((chartAt E p).map_source (mem_chart_source E p))
  exact Finset.sum_congr rfl fun i _ =>
    (complexHessian_sub (h _ hu) (h _ hv) (frame_differentiable hJ p) _ _).symm

omit [FiniteDimensional ℝ E] in
theorem complex_smul (u : E → ℝ) (j : E → E →L[ℝ] E) (c : ℝ) (z x y : E) :
    complexHessian j (c • u) z x y = c * complexHessian j u z x y := by
  have he : dc j (c • u) = c • dc j u := by
    ext w v
    simp [dc,fderiv_const_smul_field]
  simp only [complexHessian, type11, ddc, he, fderiv_const_smul_field (𝕜:=ℝ) (f:=dc j u) c,
    Pi.smul_apply, smul_apply,smul_eq_mul]
  ring

theorem Canonical.smul (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hc : Canonical n hw η f) (c : ℝ) :
    Canonical n hw (c • η) (c • f) := by
  intro p
  have hj := frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hw p)
    (center_type hw p) (center_positive hw p)
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj _ (center_skew hw p) T hT) hd
  apply (canonical_trace_at (hw:=hw) hJ p T hT e hb).mpr
  rw [Pi.smul_apply,smul_eq_mul,(canonical_trace_at (hw:=hw) hJ p T hT e hb).mp (hc p),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (complex_smul _ _ c _ _ _).symm

end MAKH.CTW
