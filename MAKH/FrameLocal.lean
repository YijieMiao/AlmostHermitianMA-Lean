module

public import MAKH.FrameRank
public import MAKH.ViscMatrix
public import MAKH.AlmostUnique

@[expose] public section
open Matrix Set Filter Topology Bundle Metric MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.Riemannian
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] {n : ℕ} [FiniteDimensional ℝ V]

theorem split_entries (e : OrthonormalBasis d ℝ V)
    {J : V → V →L[ℝ] V} {u : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (hj : ∀ X, J x (J x X) = -X)
    (bg : V → Tensor V) (v : Fin n → V) :
    entries (J x) (localForm J bg u x) v = entries (J x) (bg x) v +
      driftMatrix (J x) (fderiv ℝ J x) v (fderiv ℝ u x) +
      project (columns e (J x) v) (hessian e u x) := by
  apply Matrix.ext
  intro i k
  rw [Matrix.add_apply, Matrix.add_apply, projection_entry]
  simp only [entries, Matrix.of_apply, localForm_apply, split_hessian hu hJ hj, hj, map_neg]
  apply Complex.ext
  · change _ = _ + fderiv ℝ u x (direction (J x) (fderiv ℝ J x) (v i) (J x (v k))) + _
    ring
  · change _ = _ + fderiv ℝ u x (direction (J x) (fderiv ℝ J x) (v i) (v k)) + _
    ring

open MAKH.AH
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {J : EndField V M} {ωg χ : TwoField V M}

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem entries_cont (hJ : IsComplexField J) (hχ : IsPositiveForm J χ) (p : M)
    (v : Fin n → V) : ContinuousOn
      (fun x => entries (inFrame J p x) (inFrameForm χ p x) v) (extChartAt 𝓘(ℝ,V) p).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i k
  let A := inFrameForm χ p
  have hA : ContinuousOn A (extChartAt 𝓘(ℝ,V) p).target := (hχ.1 p).continuousOn
  have h := (hA.clm_apply (continuousOn_const (c:=v i)))
  have h₁ := h.clm_apply ((hJ.1 p).continuousOn.clm_apply (continuousOn_const (c:=v k)))
  have h₂ := h.clm_apply (continuousOn_const (c:=v k))
  convert (Complex.continuous_ofReal.comp h₁.domRestrict).add
    ((Complex.continuous_ofReal.comp h₂.domRestrict).mul (continuous_const (y:=Complex.I))) using 1
  funext x
  exact (Complex.re_add_im (entries (inFrame J p x) (inFrameForm χ p x) v i k)).symm

/-- A single fixed list of vectors and a positive ball work simultaneously
for all solutions. The determinant of χ supplies the chart density. -/
theorem chart_equation [DecidableEq d] (e : OrthonormalBasis d ℝ V)
    (hd : Module.finrank ℝ V = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (p : M) :
    ∃ (v : Fin n → V) (r η : ℝ), 0 < r ∧ 0 < η ∧ η < 1 ∧
    ∀ z ∈ closedBall (chartAt V p p) r,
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
  let x := chartAt V p p
  have ho : IsOpen X := by simpa [X,mfld_simps] using (chartAt V p).open_target
  have hx : x ∈ X := mem_extChartAt_target p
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

end MAKH.Frozen
