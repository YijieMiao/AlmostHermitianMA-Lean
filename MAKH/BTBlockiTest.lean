module

public import MAKH.BTBlockiContact
public import MAKH.BTLineManifold

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

/-- A test that dominates the density of a classical solution in a
single spanning frame also dominates its intrinsic volume ratio. -/
theorem common_test_density (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hφ : solution n hw hw φ F b)
    (p : M) {z : E} (hz : z ∈ (extChartAt I₀ p).target)
    {j : E →L[ℝ] E} (hj : inFrame J p =ᶠ[𝓝 z] fun _ => j)
    {ψ q : E → ℝ} (hψ : ContDiffAt ℝ 2 ψ z)
    (hb : ∀ X Y, Chart.complexHessian (fun _ => j) ψ z X Y = inFrameForm ωg p z X Y)
    (hq : ContDiffAt ℝ 2 q z) {v : Fin n → E} (hv : BT.SpansComplex j v)
    (hl : BT.density j v (localPotential E φ p + ψ) z ≤ BT.density j v (q + ψ) z) :
    ∃ r, testDensity n hw hw p z q r ∧ Real.exp (F ((extChartAt I₀ p).symm z) + b) ≤ r := by
  have hq' : ContDiffAt ℝ 2 (localPotential E φ p) z :=
    (potential_smoothOn hφ.1 p (by simp [mfld_simps] :
      (extChartAt I₀ p).target ⊆ (chartAt E p).target)).contDiffAt
        (extChartAt_target_mem_nhds' hz)
  have hsq := frame_square hJ p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hsq _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  have ho := frameJ_orthogonal _ hsq _ (form_skew hw p z) T hT
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hsq T) ho hd
  have ha := (testDensity_det_iff hJ hw hw p hz (localPotential E φ p) T e he _).mp
    (local_equation hJ hφ p hz)
  rw [upper_test_det_iff hJ hw hw p hz q T e he]
  have he' := hj.eq_of_nhds
  rw [testMatrix,he',bt_frame _ T e (bt_compensate p hj hψ hb hq')] at ha
  rw [testMatrix,he',bt_frame _ T e (bt_compensate p hj hψ hb hq)]
  have ha' := congrArg Complex.re ha
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha'
  rw [← ha']
  rw [he'] at hsq
  let w := fun i => T (e (.inl i))
  obtain ⟨c,hc,hv'⟩ := hv.density_factor hsq w
  change BT.density j w (localPotential E φ p + ψ) z ≤ BT.density j w (q + ψ) z
  rw [hv',hv']
  exact mul_le_mul_of_nonneg_left hl hc

end MAKH.PaperOne
