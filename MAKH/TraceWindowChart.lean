module

public import MAKH.FrameData

@[expose] public section
open Matrix Set Filter Topology Bundle Metric MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.Riemannian
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] {n : ℕ} [FiniteDimensional ℝ V]

open MAKH.AH
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}

/-- Local version of `chart_equation` around any point of the target.
The list is normalised at x, which need not be the centre of the chart.
Its rank and the ellipticity constants persist on a whole closed ball. -/
theorem chart_equation_at [DecidableEq d] (e : OrthonormalBasis d ℝ V)
    (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (p : M)
    (x : V) (hx : x ∈ (extChartAt 𝓘(ℝ,V) p).target) :
    ∃ (v : Fin n → V) (r η : ℝ), 0 < r ∧ 0 < η ∧ η < 1 ∧
    ∀ z ∈ closedBall x r,
      let J₀ := inFrame J p
      let B := entries (J₀ z) (inFrameForm χ p z) v
      z ∈ (extChartAt 𝓘(ℝ,V) p).target ∧ 0 < B.det.re ∧
      (gram (columns e (J₀ z) v)).map Complex.ofReal ∈ window d η ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      let u := localPotential V φ p
      let E := entries (J₀ z) (inFrameForm ωg p z) v +
        driftMatrix (J₀ z) (fderiv ℝ J₀ z) v (fderiv ℝ u z)
      let A := E + project (columns e (J₀ z) v) (hessian e u z)
      A.PosDef ∧ A.det.re =
        Real.exp (F ((extChartAt 𝓘(ℝ,V) p).symm z) + b + Real.log B.det.re) := by
  let X := (extChartAt 𝓘(ℝ,V) p).target
  have ho : IsOpen X := by simpa [X,mfld_simps] using (chartAt V p).open_target
  let j := inFrame J p x
  have hj := frame_square hJ p hx
  obtain ⟨T,hT⟩ := exists_metric_frame j hj _ (form_skew hχ p x)
    (form_type hχ p hx) (inFrameForm_positive hχ p hx)
  have hort := frameJ_orthogonal j hj _ (form_skew hχ p x) T hT
  obtain ⟨b,hbasis⟩ := exists_adapted _ (frameJ_sq j hj T) hort hd
  let v := fun i => T (b (.inl i))
  have hv : entries (inFrame J p x) (inFrameForm χ p x) v = 1 := by
    unfold v
    rw [entries_eq_frame,frameMatrix,pull_metric _ _ (form_type hχ p hx) T hT,
      fundamental_matrix _ hort b hbasis]
  let W := fun z => columns e (inFrame J p z) v
  have hcon (z : V) (hz : z ∈ X) : ContinuousAt W z :=
    columns_cont e ((hJ.1 p).continuousOn.continuousAt (ho.mem_nhds hz)) v
  have hnear := rank_near (hcon x hx) (columns_rank e j T b hbasis)
  let B := fun z => entries (inFrame J p z) (inFrameForm χ p z) v
  have hdc : Continuous (fun P : Matrix (Fin n) (Fin n) ℂ => P.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hc : ContinuousAt (fun z => (B z).det.re) x :=
    hdc.continuousAt.comp ((entries_cont hJ hχ p v).continuousAt (ho.mem_nhds hx))
  have hb : 0 < (B x).det.re := by simp [B,hv]
  have hU : {z | z ∈ X ∧ 0 < (B z).det.re} ∈ 𝓝 x :=
    (ho.eventually_mem hx).and (hc.eventually (lt_mem_nhds hb))
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU hnear)
  obtain ⟨η,hη,hη',hwin⟩ := compact_frame_window (isCompact_closedBall x r)
    ⟨x,mem_closedBall_self hr.le⟩ W (fun z hz => (hcon z (hsub hz).1.1).continuousWithinAt)
    (fun z hz => (hsub hz).2)
  refine ⟨v,r,η,hr,hη,hη',?_⟩
  intro z hz J₀ B₀
  obtain ⟨hm,hb₀⟩ := (hsub hz).1
  refine ⟨hm,hb₀,hwin z hz,?_⟩
  intro φ F b hs u E A
  have hder : DifferentiableAt ℝ J₀ z :=
    (ho.contDiffOn_iff.mp (hJ.1 p) hm).differentiableAt (by simp)
  have hsm : ContDiffAt ℝ 2 u z :=
    ho.contDiffOn_iff.mp (potential_smoothOn hs.1 p (by simp [X,mfld_simps])) hm
  have hj := frame_square hJ p hm
  have hne : B₀.det ≠ 0 := fun h => by
    have hh : 0 < B₀.det.re := hb₀
    simp [h] at hh
  obtain ⟨hpos,heq⟩ := change_equation hd _ hj _ _
    (localForm_skew (form_skew hw p z)) (localForm_type hj (form_type hw p hm))
    (local_positive hJ hs p hm) (form_skew hχ p z) (form_type hχ p hm)
    (inFrameForm_positive hχ p hm) v hne (Real.exp (F ((extChartAt 𝓘(ℝ,V) p).symm z) + b))
  have hdet := heq.mp (local_equation hJ hs p hm)
  rw [split_entries e hsm hder hj] at hpos hdet
  refine ⟨hpos,?_⟩
  rw [Real.exp_add, Real.exp_log hb₀]
  exact (congrArg Complex.re hdet).trans (by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl)



variable [DecidableEq d]

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem chart_coefficients_at (e : OrthonormalBasis d ℝ V) (p : M) (v : Fin n → V)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (x : V) {r : ℝ} (htrue : ∀ z ∈ closedBall x r,
      z ∈ (extChartAt 𝓘(ℝ,V) p).target ∧
      0 < (entries (inFrame J p z) (inFrameForm χ p z) v).det.re) :
    let U := closedBall x r
    let j := inFrame J p
    ∃ C : ℝ, 0 < C ∧
      Controlled (fun z => entries (j z) (inFrameForm ωg p z) v) U C ∧
      Controlled (fun z => driftMatrix (j z) (fderiv ℝ j z) v) U C ∧
      Controlled (fun z => project (columns e (j z) v)) U C ∧
      Controlled (fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re) U C := by
  intro U j
  let Y := (extChartAt 𝓘(ℝ,V) p).target
  have ho : IsOpen Y := by simpa [Y,mfld_simps] using (chartAt V p).open_target
  have hsub : U ⊆ Y := fun z hz => (htrue z hz).1
  have hj (z) (hz : z ∈ U) := ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)
  have ha : ContDiffOn ℝ ∞ (fun z => entries (j z) (inFrameForm ωg p z) v) U :=
    fun z hz => (smooth_array (smooth_entry (hj z hz)
      (ho.contDiffOn_iff.mp (hw.1 p) (hsub hz)) v)).contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ (fun z => columns e (j z) v) U :=
    fun z hz => (smooth_column e (hj z hz) v).contDiffWithinAt
  have hlog : ContDiffOn ℝ ∞
      (fun z => -Real.log (entries (j z) (inFrameForm χ p z) v).det.re) U :=
    fun z hz => (smooth_log_density (hj z hz) (ho.contDiffOn_iff.mp (hχ.1 p) (hsub hz)) v
      (htrue z hz).2.ne').neg.contDiffWithinAt
  obtain ⟨A,hA,h₁⟩ := controlled_of_smooth ha
  obtain ⟨B,hB,h₂⟩ := controlled_of_smooth ((smooth_drift ho (hJ.1 p) v).mono hsub)
  obtain ⟨W,hW,hw'⟩ := controlled_of_smooth hb
  obtain ⟨D,hD,h₃⟩ := controlled_projection hW hw'
  obtain ⟨G,hG,h₄⟩ := controlled_of_smooth hlog
  exact ⟨A+B+D+G,by positivity,h₁.mono (by linarith),h₂.mono (by linarith),
    h₃.mono (by linarith),h₄.mono (by linarith)⟩

end MAKH.Frozen

