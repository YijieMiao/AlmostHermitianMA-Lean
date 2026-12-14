module

public import MAKH.TraceBootstrapIntrinsic
public import MAKH.TraceBootstrapElliptic

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
namespace MAKH.TraceBootstrap
open MAKH.Frozen

variable {V : Type} {d ι : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

open Bundle MAKH.Boot MAKH.AH MAKH.Strong MAKH.Intrinsic
open scoped Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)

/-- A real chart equation with a smooth nonlinear residual and strictly
positive rank-one derivatives at the true C²,α solution jets. -/
theorem solution_data (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ F b)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ (r : ℝ) (α : ℝ≥0) (G : Data V V → ℝ),
      let u := localPotential V φ p
      let U := ball a r
      0 < r ∧ 0 < α ∧ α < 1 ∧ U ⊆ (extChartAt I₀ p).target ∧
      ContDiffOn ℝ 2 u U ∧ LocalHolder α U (fderiv ℝ (fderiv ℝ u)) ∧
      (∀ x ∈ U, G (state id u x) = 0) ∧
      (∀ x ∈ U, ContDiffAt ℝ ∞ G (state id u x)) ∧
      (∀ x ∈ U, Elliptic G (state id u x)) := by
  obtain ⟨s,hs₀,_,α,K,hα,hα₁,hholder⟩ :=
    holder_solution hd hn hJ hw hχ (hF.of_le (by simp)) hs p a ha
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨v,r,η,hr,hη,_,heq⟩ := chart_equation_at e hd hJ hw hχ p a ha
  let j := inFrame J p
  let U := ball a (min s r)
  let u := localPotential V φ p
  let W := fun z ↦ columns e (j z) v
  let A := fun z ↦ entries (j z) (inFrameForm ωg p z) v
  let L := fun z ↦ driftMatrix (j z) (fderiv ℝ j z) v
  let f := fun z ↦ F ((extChartAt I₀ p).symm z) + b +
    Real.log (entries (j z) (inFrameForm χ p z) v).det.re
  let G := residual e A L W f
  have hi : U ⊆ closedBall a r := (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hsub : U ⊆ (extChartAt I₀ p).target := fun _ hz ↦ (heq _ (hi hz)).1
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt V p).open_target
  have hj (z) (hz : z ∈ U) := ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)
  have hu (z) (hz : z ∈ U) : ContDiffAt ℝ 2 u z :=
    ho.contDiffOn_iff.mp (potential_smoothOn hs.1 p (by simp [mfld_simps])) (hsub hz)
  let Q := fun z ↦ A z + L z (fderiv ℝ u z) + project (W z) (evalHessian e (Jet.d2 u z))
  have he (z) (hz : z ∈ U) : (Q z).PosDef ∧ (Q z).det.re = Real.exp (f z) :=
    (heq z (hi hz)).2.2.2 φ F b hs
  have hsm (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ G (state id u z) := by
    have hA := smooth_array (smooth_entry (hj z hz) (ho.contDiffOn_iff.mp (hw.1 p) (hsub hz)) v)
    have hL := ho.contDiffOn_iff.mp (smooth_drift ho (hJ.1 p) v) (hsub hz)
    have hψ := (contMDiffWithinAt_extChartAt_symm_range (n:=∞) p (hsub hz)).contMDiffAt
      (by simp [mfld_simps])
    have hlog := smooth_log_density (hj z hz) (ho.contDiffOn_iff.mp (hχ.1 p) (hsub hz))
      v (heq z (hi hz)).2.1.ne'
    have hf : ContDiffAt ℝ ∞ f z :=
      (((hF _).comp z hψ).contDiffAt.add contDiffAt_const).add hlog
    exact residual_smooth e hA hL (smooth_column e (hj z hz) v) hf (he z hz).1
  refine ⟨min s r,α,G,lt_min hs₀ hr,hα,hα₁,hsub,
    isOpen_ball.contDiffOn_iff.mpr hu,?_,?_,hsm,?_⟩
  · intro z hz
    exact ⟨U,isOpen_ball.mem_nhds hz,K,hholder.mono (ball_subset_ball (min_le_left _ _))⟩
  · intro z hz
    change Real.log (Q z).det.re - f z = 0
    rw [(he z hz).2,Real.log_exp,sub_self]
  · intro z hz
    exact residual_elliptic e (hsm z hz) (he z hz).1 hη (heq z (hi hz)).2.2.1

end MAKH.TraceBootstrap
