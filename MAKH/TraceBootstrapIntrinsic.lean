module

public import MAKH.TraceBootstrapChart

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
namespace MAKH.TraceBootstrap
open MAKH.Frozen

variable {V d ι : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

open Bundle MAKH.AH MAKH.Strong MAKH.Intrinsic
open scoped Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)

/-- Initial local Hölder gain for the actual exterior-power MA equation,
assuming only C¹ data and the C² regularity in the definition of solution. -/
theorem holder_solution (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) 1 F) (hs : solution n hw hχ φ F b)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ (extChartAt I₀ p).target ∧
    ∃ α D : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith D α (Jet.d2 (localPotential V φ p)) (ball a r) := by
  have : NeZero (Module.finrank ℝ V) := ⟨by rw [hd]; positivity⟩
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨v,r,η,hr,hη,hη₁,heq⟩ := chart_equation_at e hd hJ hw hχ p a ha
  let j := inFrame J p
  let Q := closedBall a r
  let u := localPotential V φ p
  let W := fun z ↦ columns e (j z) v
  let E := fun z ↦ entries (j z) (inFrameForm ωg p z) v +
    driftMatrix (j z) (fderiv ℝ j z) v (fderiv ℝ u z)
  let f := fun z ↦ F ((extChartAt I₀ p).symm z) + b +
    Real.log (entries (j z) (inFrameForm χ p z) v).det.re
  have hsub : Q ⊆ (extChartAt I₀ p).target := fun _ hz ↦ (heq _ hz).1
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt V p).open_target
  have hj (z) (hz : z ∈ Q) := ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)
  have hu (z) (hz : z ∈ Q) : ContDiffAt ℝ 2 u z :=
    ho.contDiffOn_iff.mp (potential_smoothOn hs.1 p (by simp [mfld_simps])) (hsub hz)
  refine ⟨r/2,half_pos hr,(closedBall_subset_closedBall (half_le_self hr.le)).trans hsub,
    holder_ma e hr hη hη₁.le u f E W hu ?_ ?_
      (fun z hz ↦ (smooth_column e (hj z hz) v).of_le (by simp))
      (fun z hz ↦ (heq z hz).2.2.1) (fun z hz ↦ (heq z hz).2.2.2 φ F b hs)⟩
  · intro z hz
    have hψ := (contMDiffWithinAt_extChartAt_symm_range (n:=1) p (hsub hz)).contMDiffAt
      (by simp [mfld_simps])
    have hlog := smooth_log_density (hj z hz) (ho.contDiffOn_iff.mp (hχ.1 p) (hsub hz))
      v (heq z hz).2.1.ne'
    exact (((hF _).comp z hψ).contDiffAt.add contDiffAt_const).add (hlog.of_le (by simp))
  · intro z hz
    have hA := smooth_array (smooth_entry (hj z hz) (ho.contDiffOn_iff.mp (hw.1 p) (hsub hz)) v)
    have hL := ho.contDiffOn_iff.mp (smooth_drift ho (hJ.1 p) v) (hsub hz)
    exact (hA.of_le (by simp)).add
      ((hL.of_le (by simp)).clm_apply ((hu z hz).fderiv_right (m:=1) le_rfl))

end MAKH.TraceBootstrap
