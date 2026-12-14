module

public import MAKH.CTWKernel

@[expose] public section
noncomputable section
open Bundle Module Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.CTW
open AH Intrinsic Chart Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)

/-- At any point of a fixed chart there is one real frame and one drift
vector representing the linearized logarithmic volume for every potential.
Neither the frame nor the drift depends on the test function. -/
theorem local_trace_frame (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (z : E) (hz : z ∈ (extChartAt I₀ p).target) :
    ∃ (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (b : E),
      ∀ (v g : M → ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v → Canonical n hw v g →
        2 * g ((extChartAt I₀ p).symm z) =
          (∑ i, fderiv ℝ (fderiv ℝ (localPotential E v p)) z (T (e i)) (T (e i))) +
            fderiv ℝ (localPotential E v p) z b := by
  have hj := frame_square hJ p hz
  let j := inFrame J p
  let A := inFrameForm ωg p z
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj A (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj A (form_skew hw p z) T hT) hd
  let X (i : Fin n) := T (e (.inl i))
  have hX (i : Fin n) : T (e (.inr i)) = j z (X i) := by rw [he,frameJ_apply]
  let b := ∑ i, drift 0 j z (X i)
  refine ⟨T,e,b,?_⟩
  intro v g hv hg
  have htrace := (logVariation_iff_trace _ hj A _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz) (direction_skew _ _ _)
    (direction_type (localPotential E v p) hj) T hT e he _).mp
      (canonical_chart hJ hv hg p hz)
  have ho : IsOpen (extChartAt I₀ p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  have hv' : ContDiffAt ℝ 2 (localPotential E v p) z :=
    ho.contDiffOn_iff.mp (potential_smoothOn hv p (by simp [mfld_simps])) hz
  have hj' : DifferentiableAt ℝ j z := (ho.contDiffOn_iff.mp (hJ.1 p) hz).differentiableAt (by simp)
  have ht := trace_projection (Γ:=0) (fun _ _ => rfl) hj hv' hj' X
  simp only [direction_apply] at htrace
  rw [htrace,ht,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [realHessian,zero_apply,map_zero,sub_zero,map_smul,
    smul_eq_mul,hX]
  unfold b X j
  ring

end MAKH.CTW

