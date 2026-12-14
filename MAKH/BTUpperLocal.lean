module

public import MAKH.BTDensityPSH
public import MAKH.ViscMatrix

@[expose] public section
noncomputable section

open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
    {j : E →L[ℝ] E} {ψ q : E → ℝ} {z : E}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 900000


omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
/-- Exact compensation of the background by its local potential. The
complex structure need only be constant near the evaluation point. -/
theorem bt_compensate (p : M) (hj : inFrame J p =ᶠ[𝓝 z] fun _ => j)
    (hψ : ContDiffAt ℝ 2 ψ z)
    (hb : ∀ X Y, Chart.complexHessian (fun _ => j) ψ z X Y = inFrameForm ωg p z X Y)
    (hq : ContDiffAt ℝ 2 q z) (V W : E) :
    Chart.complexHessian (fun _ => j) (q+ψ) z V W =
      localForm (inFrame J p) (inFrameForm ωg p) q z V W := by
  have he : Chart.dc (inFrame J p) q =ᶠ[𝓝 z] Chart.dc (fun _ => j) q := by
    filter_upwards [hj] with t ht
    simp only [Chart.dc,ht]
  have hh : Chart.complexHessian (inFrame J p) q z V W =
      Chart.complexHessian (fun _ => j) q z V W := by
    simp only [Chart.complexHessian,Chart.type11,Chart.ddc,hj.eq_of_nhds,he.fderiv_eq]
  have h := Chart.complexHessian_sub (show ContDiffAt ℝ 2 (q+ψ) z from hq.add hψ) hψ (differentiableAt_const j) V W
  have hz' : (fun y => (q + ψ) y - ψ y) = q := by ext; simp
  rw [hz',hb] at h
  rw [localForm_apply,hh,h]
  ring

omit [FiniteDimensional ℝ E] in
/-- The frame matrix and the local density use exactly the same real
pairing and the same sign convention for the imaginary part. -/
theorem bt_frame (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E ≃L[ℝ] E)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ V W, Chart.complexHessian (fun _ => j) q z V W = B V W) :
    frameMatrix j B T e = BT.matrix j (fun i => T (e (.inl i))) q z := by
  ext i k
  simp only [frameMatrix,formMatrix,Matrix.of_apply,formPair,pullForm_apply,
    frameJ_apply,BT.matrix,hb]

/-- The normalized exterior density inequality follows by constructing
an adapted frame and using the local determinant inequality in that frame. -/
theorem bt_testDensity (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (hz : z ∈ (extChartAt I₀ p).target)
    (hj : inFrame J p =ᶠ[𝓝 z] fun _ => j) (hψ : ContDiffAt ℝ 2 ψ z)
    (hb : ∀ X Y, Chart.complexHessian (fun _ => j) ψ z X Y = inFrameForm ωg p z X Y)
    (hq : ContDiffAt ℝ 2 q z) (a : ℝ)
    (h : ∀ v : Fin n → E, a * BT.density j v ψ z ≤ BT.density j v (q+ψ) z) :
    ∃ r, testDensity n hw hw p z q r ∧ a ≤ r := by
  have hs := frame_square hJ p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hs _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  have ho := frameJ_orthogonal _ hs _ (form_skew hw p z) T hT
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hs T) ho hd
  rw [upper_test_det_iff hJ hw hw p hz q T e he,referenceMatrix,testMatrix,
    hj.eq_of_nhds,bt_frame _ T e hb,bt_frame _ T e (bt_compensate p hj hψ hb hq)]
  exact h _

end MAKH.AH
