module

public import MAKH.TraceWindowChange
public import MAKH.TraceWindowChart

@[expose] public section
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH MAKH.CTW MAKH.TwoPoint Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section
namespace MAKH.Frozen
variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] {n : ℕ}
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}

set_option maxHeartbeats 1800000 in
/-- Local chart data for the freezing estimate in MA Lemma 4.1, at an
arbitrary coordinate point. The intrinsic trace bound is the only second
order estimate required and all constants precede the solution. -/
theorem local_trace_data (e : OrthonormalBasis d ℝ V) (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (p : M) (z₀ : V) (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ,V) p).target) (K T : ℝ) (ht : 0 < T) :
    ∃ (v : Fin n → V) (r η C c T₁ : ℝ),
    let U := closedBall z₀ r
    let j := inFrame J p
    let D := fun z => entries (j z) (inFrameForm ωg p z) v
    let L := fun z => driftMatrix (j z) (fderiv ℝ j z) v
    let P := fun z => project (columns e (j z) v)
    let G := fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re
    0 < r ∧ 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < c ∧ 0 < T₁ ∧
    U ⊆ (extChartAt 𝓘(ℝ,V) p).target ∧
    Controlled D U C ∧ Controlled L U C ∧ Controlled P U C ∧ Controlled G U C ∧
    (∀ z ∈ U, (gram (columns e (j z) v)).map Complex.ofReal ∈ window d η) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b → (∀ x, |F x| ≤ K) →
    TraceDensity n hw hχ φ τ → (∀ x, τ x ≤ T) →
    ∀ z ∈ U,
    let u := localPotential V φ p
    let A := D z + L z (fderiv ℝ u z) + P z (hessian e u z)
    A.PosDef ∧ c ≤ A.det.re ∧ A.trace.re ≤ T₁ ∧
      A.det.re = Real.exp (F ((extChartAt 𝓘(ℝ,V) p).symm z) + b - G z) := by
  let _ : Nonempty M := ⟨p⟩
  obtain ⟨v,r,η,hr,hη,hη',heq⟩ := chart_equation_at e hd hJ hw hχ p z₀ hz₀
  let U := closedBall z₀ r
  let j := inFrame J p
  let B := fun z => entries (j z) (inFrameForm χ p z) v
  have hsub : U ⊆ (extChartAt 𝓘(ℝ,V) p).target := fun z hz => (heq z hz).1
  obtain ⟨C,hC,hD,hL,hP,hG⟩ := chart_coefficients_at e p v hJ hw hχ z₀
    (r:=r) (fun z hz => ⟨hsub hz,(heq z hz).2.1⟩)
  obtain ⟨C₀,_,hb⟩ := density_bounds hd hJ hw hχ K
  have htc : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hbc : ContinuousOn (fun z => (B z).trace.re) U :=
    htc.comp_continuousOn ((entries_cont hJ hχ p v).mono hsub)
  obtain ⟨R,hR⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hbc
  refine ⟨v,r,η,C,Real.exp (-(K+C₀+C)),T * max 1 R,hr,hη,hη',hC,Real.exp_pos _,
    mul_pos ht (lt_max_of_lt_left one_pos),hsub,hD,hL,hP,hG,
    fun z hz => (heq z hz).2.2.1,?_⟩
  intro φ F b τ hs hF htau hτ z hz u A
  have htr := traceAtMost_of_density hd hJ hs.1 htau p (hsub hz) (hτ _)
  obtain ⟨ha,hd'⟩ := (heq z hz).2.2.2 φ F b hs
  refine ⟨ha,?_,?_,?_⟩
  · rw [hd',Real.exp_le_exp]
    have hlog := hG.1 z hz
    rw [Real.norm_eq_abs,abs_neg] at hlog
    linarith only [(abs_le.mp (hF ((extChartAt 𝓘(ℝ,V) p).symm z))).1,
      (abs_le.mp (hb φ F b hs hF).1).1, (abs_le.mp hlog).1]
  · have hz' := hsub hz
    have hj := frame_square hJ p hz'
    have h := chart_trace hd _ hj _ _
      (localForm_skew (form_skew hw p z)) (localForm_type hj (form_type hw p hz'))
      (local_positive hJ hs p hz') (form_skew hχ p z) (form_type hχ p hz')
      (inFrameForm_positive hχ p hz') htr v
    have ho : IsOpen (extChartAt 𝓘(ℝ,V) p).target := by
      simpa [mfld_simps] using (chartAt V p).open_target
    have hder : DifferentiableAt ℝ j z :=
      (ho.contDiffOn_iff.mp (hJ.1 p) hz').differentiableAt (by simp)
    have hsm : ContDiffAt ℝ 2 u z :=
      ho.contDiffOn_iff.mp (potential_smoothOn hs.1 p (by simp [mfld_simps])) hz'
    rw [split_entries e hsm hder hj] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hR z hz).trans (le_max_right _ _))) ht.le)
  · simpa only [sub_neg_eq_add] using hd'

end MAKH.Frozen

