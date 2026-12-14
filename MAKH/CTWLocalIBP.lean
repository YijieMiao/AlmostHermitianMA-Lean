module

public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

@[expose] public section

noncomputable section
open Metric Filter Set Topology TopologicalSpace MeasureTheory TauCeti TauCeti.PDE InnerProductSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace MAKH.CTW

variable {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {V : Opens (EuclideanSpace ℝ d)}

/-- The conormal components associated with a variable matrix. -/
def localFlux (a : F₀ → Matrix d d ℝ) (u : F₀ → ℝ) (i : d) (x : F₀) : ℝ :=
  ∑ j, a x i j * fderiv ℝ u x (e j)

/-- The divergence of the rows evaluated on the derivative of the test potential. -/
def localDivergence (a : F₀ → Matrix d d ℝ) (u : F₀ → ℝ) (x : F₀) : ℝ :=
  ∑ i, fderiv ℝ (localFlux a u i) x (e i)

/-- The vector resulting from moving derivatives past the leading coefficients. -/
def divergenceDrift (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀) (x : F₀) : F₀ :=
  (∑ j, (∑ i, fderiv ℝ (fun z => a z i j) x (e i)) • e j) - b x

variable {a : (EuclideanSpace ℝ d) → Matrix d d ℝ} {u : (EuclideanSpace ℝ d) → ℝ}

theorem localFlux_smooth (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (i : d) : ContDiffOn ℝ 1 (localFlux a u i) V := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ u) V := hu.fderiv_of_isOpen V.isOpen (by norm_num)
  exact ContDiffOn.sum fun j _ =>
    ((ha i j).of_le (by simp)).mul (hd.clm_apply contDiffOn_const)

/-- Rowwise integration by parts with no condition on the boundary values
of the potential. Compact support applies only to the test function. -/
theorem localFlux_test (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (φ : 𝓓(V, ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (∇ (φ : F₀ → ℝ) x) (∇ u x)) volume ∧
    Integrable (fun x => φ x * localDivergence a u x) volume ∧
    (∫ x, matrixBilinearForm (a x) (∇ (φ : F₀ → ℝ) x) (∇ u x)) =
      -∫ x, φ x * localDivergence a u x := by
  let A := fun i x => fderiv ℝ (φ : F₀ → ℝ) x (e i) * localFlux a u i x
  let B := fun i x => φ x * fderiv ℝ (localFlux a u i) x (e i)
  have hs := localFlux_smooth ha hu
  have hi (i : d) : Integrable (A i) volume :=
    integrable_fderiv_smul_of_locallyIntegrableOn
      ((hs i).continuousOn.locallyIntegrableOn V.isOpen.measurableSet) φ (e i)
  have hj (i : d) : Integrable (B i) volume :=
    φ.integrable_smul (((hs i).continuousOn_fderiv_of_isOpen V.isOpen le_rfl).clm_apply
      continuousOn_const |>.locallyIntegrableOn V.isOpen.measurableSet)
  have hab (i : d) : (∫ x, A i x) = -∫ x, B i x := by
    obtain ⟨_,hl⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
    have h := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ:=volume) V.isOpen (hs i)
      hl φ.hasCompactSupport φ.tsupport_subset (e i)
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards with x
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have he₁ : (fun x => matrixBilinearForm (a x) (∇ (φ : F₀ → ℝ) x) (∇ u x)) =
      fun x => ∑ i, A i x := by
    funext x
    rw [matrixBilinearForm_apply]
    change (∑ i, (∇ (φ : F₀ → ℝ) x) i * ∑ j, a x i j * (∇ u x) j) = _
    simp only [← EuclideanSpace.inner_basisFun_real,inner_gradient_left,A,localFlux]
  have he₂ : (fun x => φ x * localDivergence a u x) = fun x => ∑ i, B i x := by
    funext x
    simp only [localDivergence,Finset.mul_sum,B]
  rw [he₁,he₂]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),
    integrable_finsetSum _ (fun i _ => hj i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hj i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hab i

end MAKH.CTW
