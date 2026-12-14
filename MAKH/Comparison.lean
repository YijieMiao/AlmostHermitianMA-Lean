module

public import MAKH.Normalization

@[expose] public section

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
namespace MAKH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection is linear in the potential, even for variable J. -/
theorem Chart.complexHessian_sub {u w : E → ℝ} {J : E → E →L[ℝ] E} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (hJ : DifferentiableAt ℝ J x) (X Y : E) :
    Chart.complexHessian J (fun z => u z - w z) x X Y =
      Chart.complexHessian J u x X Y - Chart.complexHessian J w x X Y := by
  have he : Chart.dc J (fun z => u z - w z) =ᶠ[𝓝 x] (Chart.dc J u - Chart.dc J w) := by
    filter_upwards [hu.eventually (by decide),hw.eventually (by decide)] with y h k
    ext v
    simp [Chart.dc, fderiv_fun_sub (h.differentiableAt (by decide))
      (k.differentiableAt (by decide))]
    ring
  have hdc (f : E → ℝ) (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (Chart.dc J f) x :=
    (((hf.fderiv_right (m := 1) le_rfl).differentiableAt_one).clm_comp hJ).fun_neg
  simp only [Chart.complexHessian, Chart.type11, Chart.ddc, he.fderiv_eq,
    fderiv_sub (hdc u hu) (hdc w hw), _root_.sub_apply]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Necessary matrix identities in a unitary frame. V may be any function here.
The dimension, charts, frames and background are common to both potentials.
This is not an intrinsic definition of a solution or an equivalence result. -/
def InUnitaryCoordinates (J : M → E → E →L[ℝ] E) (V : M → (ι → ℂ) → E)
    (G F φ : M → ℝ) (b : ℝ) (A : M → Matrix ι ι ℂ) : Prop :=
  Continuous φ ∧
  (∀ x, ContDiffAt ℝ 2 (localPotential E φ x) (chartAt E x x)) ∧
  (∀ x, (A x).PosDef) ∧
  (∀ x v, (star v ⬝ᵥ A x *ᵥ v).re = (star v ⬝ᵥ v).re +
    Chart.complexHessian (J x) (localPotential E φ x) (chartAt E x x)
      (V x v) (J x (chartAt E x x) (V x v))) ∧
  (∀ x, (A x).det.re = Real.exp (F x + b - G x))

variable [CompactSpace M] [Nonempty M]
  {F G F' φ w : M → ℝ} {b c : ℝ} {J : M → E → E →L[ℝ] E}
  {V : M → (ι → ℂ) → E} {A B : M → Matrix ι ι ℂ}

theorem density_comparison
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ha : InUnitaryCoordinates J V G F φ b A)
    (hb : InUnitaryCoordinates J V G F' w c B) :
    ∃ y, (∀ z, φ z - w z ≤ φ y - w y) ∧ A y ≤ B y ∧ F y + b ≤ F' y + c := by
  obtain ⟨hφ,hu,hA,hQ,he⟩ := ha
  obtain ⟨hw,hv,hB,hP,hf⟩ := hb
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hφ.sub hw).continuousOn
  have hmax : IsLocalMax (fun z => localPotential E φ y z - localPotential E w y z)
      (chartAt E y y) := by
    apply Eventually.of_forall
    intro z
    simp only [localPotential, Function.comp_apply, (chartAt E y).left_inv (mem_chart_source E y)]
    exact hy (mem_univ _)
  have hle : A y ≤ B y := by
    apply matrix_order_of_quadratic (hA y).isHermitian (hB y).isHermitian
    intro v
    have hl := Chart.complexHessian_nonpos (hJJ y) ((hu y).sub (hv y)) (hJ y) hmax (V y v)
    rw [Chart.complexHessian_sub (hu y) (hv y) (hJ y)] at hl
    rw [hQ, hP]
    exact add_le_add le_rfl (sub_nonpos.mp hl)
  have hd := det_mono_pos (hA y) hle
  rw [he, hf, Real.exp_le_exp] at hd
  exact ⟨y,fun z => hy (mem_univ z),hle,by linarith only [hd]⟩

/-- MA §4.2, uniqueness of the additive normalizing constant. The
strong maximum principle for the potential is a separate step. -/
theorem normalization_unique
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ha : InUnitaryCoordinates J V G F φ b A)
    (hb : InUnitaryCoordinates J V G F w c B) : b = c := by
  obtain ⟨_, _, _, h⟩ := density_comparison hJ hJJ ha hb
  obtain ⟨_, _, _, k⟩ := density_comparison hJ hJJ hb ha
  linarith only [h,k]

/-- Bounds for the normalization and density, uniform in the potential. -/
theorem normalization_uniform {K L : ℝ}
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ha : InUnitaryCoordinates J V G F φ b A)
    (hf : ∀ x, |F x| ≤ K) (hg : ∀ x, |G x| ≤ L) :
    |b| ≤ K + L ∧ ∀ z, Real.exp (-(2 * (K + L))) ≤ (A z).det.re ∧
      (A z).det.re ≤ Real.exp (2 * (K + L)) := by
  obtain ⟨hφ,hu,hA,hQ,he⟩ := ha
  obtain ⟨x,y,_,_,_,_,hl,hr⟩ :=
    normalization_bounds φ F G b J V A hφ hu hJ hJJ hA hQ he
  have h : |b| ≤ K + L := by
    rw [abs_le]
    constructor
    · linarith only [hl,(abs_le.mp (hg x)).1,(abs_le.mp (hf x)).2]
    · linarith only [hr,(abs_le.mp (hg y)).2,(abs_le.mp (hf y)).1]
  refine ⟨h,fun z => ?_⟩
  rw [he, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp (hf z), abs_le.mp (hg z)]

end MAKH
