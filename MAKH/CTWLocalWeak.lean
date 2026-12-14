module

public import MAKH.CTWLocalProduct

@[expose] public section

noncomputable section
open Metric Filter Set Topology TopologicalSpace MeasureTheory TauCeti TauCeti.PDE InnerProductSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace MAKH.CTW

variable {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {V : Opens (EuclideanSpace ℝ d)}

/-- Classical nondivergence-form trace equals the variational operator.
We use a local representative of the Sobolev class, so all derivatives
of that representative are taken *inside* the chart. -/
theorem energy_trace (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀) (u g : F₀ → ℝ) (s : ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (hg : ContinuousOn g V)
    (ht : ∀ x ∈ V, 2 * g x = (∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (e i) (e j)) + fderiv ℝ u x (b x))
    (w : W1p volume V 2) (hw : W1p.value w =ᵐ[volume.restrict (V : Set _)] u)
    (φ : 𝓓(V,ℝ)) :
    energyFormH1 a (divergenceDrift a b) (fun _ => 2*s) w (W1p.ofTestFunctionₗ volume V 2 φ) =
      (∫ x in (V : Set _), φ x * (-2 * g x)) +
        (2*s) * ∫ x in (V : Set _), φ x * u x := by
  let A := fun x => matrixBilinearForm (a x) (∇ (φ : F₀ → ℝ) x) (∇ u x)
  let D := fun x => φ x * localDivergence a u x
  let F := fun x => φ x * (-2 * g x)
  let H := fun x => φ x * u x
  obtain ⟨hi,hj,hij⟩ := localFlux_test ha hu φ
  have hF : Integrable F volume := φ.integrable_smul (f := fun x => -2 * g x)
    ((continuousOn_const.mul hg).locallyIntegrableOn V.isOpen.measurableSet)
  have hH : Integrable H volume := φ.integrable_smul
    (hu.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
  have hz : energyFormH1 a (divergenceDrift a b) (fun _ => 2*s) w
      (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x in (V : Set _), A x + D x + F x + (2*s)*H x := by
    rw [energyFormH1_def]
    apply integral_congr_ae
    have hv := W1p.gradient_ae_eq_of_contDiffOn w (hu.of_le (by norm_num)) hw
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet,hw,hv,
      W1p.value_ofTestFunctionₗ_ae (mu:=volume) (p:=2) φ,
      gradientTestFunctionLp_apply_ae (mu:=volume) 2 φ] with x hx h1 h2 h3 h4
    rw [energyIntegrand_apply,jetField_apply,jetField_apply]
    simp only [W1p.gradient_ofTestFunctionₗ,h1,h2,h3,h4,massForm_apply]
    rw [corrected_trace ha hu b x hx _ _ (ht x hx)]
    unfold A D F H
    ring
  rw [hz]
  have hp (x : F₀) (hx : x ∉ (V : Set _)) : φ x = 0 := φ.zero_on_compl hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hx' : ∇ (φ : F₀ → ℝ) x = 0 :=
        gradient_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
      simp [A,D,F,H,hp x hx,hx']),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hp x hx,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hp x hx,zero_mul])]
  erw [integral_add ((hi.add hj).add hF) (hH.const_mul (2*s)), integral_add (hi.add hj) hF,
    integral_add hi hj, integral_const_mul, hij, neg_add_cancel, zero_add]

end MAKH.CTW
