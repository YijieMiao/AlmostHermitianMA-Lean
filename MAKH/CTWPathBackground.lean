module

public import MAKH.CTWPathAdmissible

@[expose] public section

/-!
# The deformed smooth background at a solution of (6.1)

The deformed form lives on the tangent bundle. Its smoothness follows
from the transformation laws for the complex Hessian on chart overlaps.
-/

noncomputable section

open Bundle Filter Topology Set Module ContinuousLinearMap
open scoped Manifold ContDiff
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

/-- Pull back a center-chart tensor to the actual tangent spaces. -/
def liftForms (A : M → Tensor E) : TwoField E M := fun x ↦
  let T : TangentSpace 𝓘(ℝ,E) x →L[ℝ] E := (chartTangent x (chartAt E x x)).inverse
  ((compL ℝ _ E ℝ).flip T).comp ((A x).comp T)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem liftForms_center (A : M → Tensor E) (p : M) :
    atCenter (liftForms A) p = A p := by
  ext X Y
  let z := extChartAt 𝓘(ℝ,E) p p
  let w : M → E → E → ℝ := fun x v u ↦ liftForms A x v u
  change w ((extChartAt 𝓘(ℝ,E) p).symm z) (chartTangent p z X) (chartTangent p z Y) = _
  have he : (extChartAt 𝓘(ℝ,E) p).symm z = p :=
    (extChartAt 𝓘(ℝ,E) p).left_inv (mem_extChartAt_source p)
  rw [he]
  change A p ((chartTangent p z).inverse (chartTangent p z X))
    ((chartTangent p z).inverse (chartTangent p z Y)) = _
  have hi := chartTangent_invertible p (mem_extChartAt_target (I := 𝓘(ℝ,E)) p)
  rw [hi.inverse_apply_eq.mpr (rfl : chartTangent p z X = _),
    hi.inverse_apply_eq.mpr (rfl : chartTangent p z Y = _)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
private theorem center_intertwines (J : EndField E M) (p : M)
    (V : TangentSpace 𝓘(ℝ,E) p) :
    let z := chartAt E p p
    let T := (chartTangent p z).inverse
    T (J p V) = inFrame J p z (T V) := by
  let z := extChartAt 𝓘(ℝ,E) p p
  let j : M → E → E := fun x v ↦ J x v
  have hi := chartTangent_invertible p (mem_extChartAt_target (I := 𝓘(ℝ,E)) p)
  have he : (extChartAt 𝓘(ℝ,E) p).symm z = p :=
    (extChartAt 𝓘(ℝ,E) p).left_inv (mem_extChartAt_source p)
  apply hi.inverse_apply_eq.mpr
  refine Eq.trans ?_ (frame_intertwines J p (mem_extChartAt_target p)
    ((chartTangent p z).inverse V)).symm
  change j p V = j ((extChartAt 𝓘(ℝ,E) p).symm z) (chartTangent p z ((chartTangent p z).inverse V))
  rw [he]
  exact congrArg (j p) (hi.inverse_apply_eq.mp (rfl : (chartTangent p z).inverse V = _))

variable {J : EndField E M} {ωg χ : TwoField E M} {φ F : M → ℝ} {b : ℝ}

theorem liftForms_chart (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ) (ωg : TwoField E M)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    inFrameForm (liftForms (potentialForm φ (inFrame J) (atCenter ωg))) p z =
      localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z := by
  ext X Y
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  rw [change_form p q hz hq,change_potential p q hz hq hu hJ]
  exact DFunLike.congr_fun (DFunLike.congr_fun (liftForms_center _ q) _) _

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- The smooth positive form used as the background of the linearized
problem exists for any smooth solution, including those with χ ≠ ωg. -/
theorem solution_background (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (hs : solution n hw hχ φ F b) :
    IsPositiveForm J (liftForms (potentialForm φ (inFrame J) (atCenter ωg))) := by
  let A := potentialForm φ (inFrame J) (atCenter ωg)
  refine ⟨fun p ↦ ?_,fun p X Y ↦ ?_,fun p X Y ↦ ?_,fun p X hX ↦ ?_⟩
  · apply contDiffOn_clm_apply.mpr
    intro X
    apply contDiffOn_clm_apply.mpr
    intro Y
    have ho : IsOpen (extChartAt 𝓘(ℝ,E) p).target := by
      simpa [mfld_simps] using (chartAt E p).open_target
    apply ho.contDiffOn_iff.mpr
    intro z hz
    have hj := ho.contDiffOn_iff.mp (hJ.1 p) hz
    have hw' := ho.contDiffOn_iff.mp (hw.1 p) hz
    have hc := smooth_in_chart hu p z (by simpa [mfld_simps] using hz)
    have hdc : ContDiffAt ℝ ∞ (dc (inFrame J p) (localPotential E φ p)) z :=
      ((hc.fderiv_right (m := ∞) (by simp)).clm_comp hj).neg
    have hd := hdc.fderiv_right (m := ∞) (by simp)
    have hx := hj.clm_apply (contDiffAt_const (c := X))
    have hy := hj.clm_apply (contDiffAt_const (c := Y))
    have h : ContDiffAt ℝ ∞ (fun y ↦
        localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) y X Y) z := by
      simp only [localForm_apply, complexHessian,type11,ddc]
      refine ((hw'.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add ?_
      exact (((((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
          ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
            (((hd.clm_apply hx).clm_apply hy).sub ((hd.clm_apply hy).clm_apply hx))).div_const _).div_const _
    apply h.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with y hy
    rw [liftForms_chart hJ hs.1 ωg p hy]
  · exact potentialForm_skew φ (inFrame J) _ p (center_skew hw p) _ _
  · let z := chartAt E p p
    let T := (chartTangent p z).inverse
    change A p (T (J p X)) (T (J p Y)) = A p (T X) (T Y)
    rw [center_intertwines J p X, center_intertwines J p Y]
    exact potentialForm_type φ (inFrame J) _ p (frame_square hJ p (mem_extChartAt_target p))
      (center_type hw p) _ _
  · let z := chartAt E p p
    let T := (chartTangent p z).inverse
    change 0 < A p (T X) (T (J p X))
    rw [center_intertwines J p X]
    exact hs.2.2.1 p _ (fun he ↦ hX (((chartTangent_invertible p
      (mem_extChartAt_target p)).inverse_apply_eq.mp he).trans (map_zero _)))

end MAKH.CTW
