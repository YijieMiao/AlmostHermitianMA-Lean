module
public import MAKH.KahlerMassIntegrable

@[expose] public section
noncomputable section

open Bundle Manifold Filter Topology
open MAKH.KahlerMass
open scoped Manifold ContDiff
namespace MAKH.Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {J : E → E →L[ℝ] E} {z : E}

set_option maxHeartbeats 650000

/-- The real-linear map t ↦ at, used to complexify one-forms. -/
def coeff (a : ℂ) : ℝ →L[ℝ] ℂ := a • Complex.ofRealCLM

/-- A linear combination of the actual real one-forms du and dᶜu. -/
def one (a b : ℂ) (J : E → E →L[ℝ] E) (u : E → ℝ) (z : E) : E →L[ℝ] ℂ :=
  (coeff a).comp (fderiv ℝ u z) + (coeff b).comp (Chart.dc J u z)

/-- Projection of du to type (1,0). -/
def del (J : E → E →L[ℝ] E) (u : E → ℝ) :=
  one (1/2) (Complex.I/2) J u

/-- Projection of du to type (0,1). -/
def delBar (J : E → E →L[ℝ] E) (u : E → ℝ) :=
  one (1/2) (-Complex.I/2) J u

theorem one_apply (a b : ℂ) (J : E → E →L[ℝ] E) (u : E → ℝ) (z X : E) :
    one a b J u z X = a*(fderiv ℝ u z X : ℂ) - b*(fderiv ℝ u z (J z X) : ℂ) := by
  simp [one,coeff,Chart.dc,sub_eq_add_neg]

theorem decomposition (hJ : ∀ X, J z (J z X) = -X) (u : E → ℝ) (X : E) :
    del J u z (J z X) = Complex.I * del J u z X ∧
    delBar J u z (J z X) = -Complex.I * delBar J u z X ∧
    (fderiv ℝ u z X : ℂ) = del J u z X + delBar J u z X ∧
    (Chart.dc J u z X : ℂ) = Complex.I*(delBar J u z X - del J u z X) := by
  simp only [del,delBar,one_apply,hJ,map_neg,Complex.ofReal_neg,Chart.dc,
    neg_apply,ContinuousLinearMap.comp_apply]
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Exterior derivative of a complex-valued one-form on a real coordinate space. -/
def exterior (w : E → E →L[ℝ] ℂ) (z X Y : E) : ℂ :=
  extDeriv (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (w y)) z
    (fun i : Fin 2 => if i = 0 then X else Y)

theorem exterior_one (a b : ℂ) (hu : ContDiffAt ℝ 2 u z) (hJ : DifferentiableAt ℝ J z)
    (X Y : E) :
    exterior (one a b J u) z X Y = b * (Chart.ddc J u z X Y : ℂ) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m:=1) le_rfl).differentiableAt_one
  have hc : DifferentiableAt ℝ (Chart.dc J u) z := (hd.clm_comp hJ).fun_neg
  have hw : DifferentiableAt ℝ (one a b J u) z :=
    ((differentiableAt_const (coeff a)).clm_comp hd).add
      ((differentiableAt_const (coeff b)).clm_comp hc)
  have hω : DifferentiableAt ℝ
      (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (one a b J u y)) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
      (0 : Fin 1)).differentiableAt.comp z hw
  have hv (V W : E) : fderiv ℝ (fun y => one a b J u y V) z W =
      a*(fderiv ℝ (fderiv ℝ u) z W V : ℂ) + b*(fderiv ℝ (Chart.dc J u) z W V : ℂ) := by
    change fderiv ℝ (fun y => coeff a (fderiv ℝ u y V) + coeff b (Chart.dc J u y V)) z W = _
    have hd' := hd.clm_apply (differentiableAt_const V)
    have hc' := hc.clm_apply (differentiableAt_const V)
    erw [fderiv_fun_add ((coeff a).differentiableAt.comp z hd')
        ((coeff b).differentiableAt.comp z hc'),add_apply]
    erw [fderiv_comp z (coeff a).differentiableAt hd',fderiv_comp z (coeff b).differentiableAt hc']
    rw [(coeff a).hasFDerivAt.fderiv,(coeff b).hasFDerivAt.fderiv]
    simp [fderiv_clm_apply hd (differentiableAt_const V),fderiv_clm_apply hc (differentiableAt_const V),
      coeff]
  rw [exterior,extDeriv_apply hω,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,← sub_eq_add_neg]
  change fderiv ℝ (fun y => one a b J u y Y) z X - fderiv ℝ (fun y => one a b J u y X) z Y = _
  rw [hv,hv,hu.isSymmSndFDerivAt (by simp) X Y,Chart.ddc,Complex.ofReal_sub]
  ring

/-- The (1,1)-part of the exterior derivative of a pure one-form. -/
def mixed (J : E → E →L[ℝ] E) (w : E → E →L[ℝ] ℂ) (z X Y : E) : ℂ :=
  (exterior w z X Y + exterior w z (J z X) (J z Y))/2

theorem complex_hessian (hu : ContDiffAt ℝ 2 u z) (hJ : DifferentiableAt ℝ J z) (X Y : E) :
    (Chart.complexHessian J u z X Y : ℂ) = Complex.I * mixed J (delBar J u) z X Y := by
  simp only [mixed,delBar,exterior_one _ _ hu hJ,Chart.complexHessian,Chart.type11,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add]
  ring_nf
  simp [Complex.I_sq]
  ring

end MAKH.Dolbeault
