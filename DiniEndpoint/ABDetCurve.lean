module

public import DiniEndpoint.ABWeights
public import MAKH.AccelJet
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Two differentiations of the logarithmic determinant along a smooth
Hermitian curve, retaining the acceleration and the full row sum. -/
@[expose] public section
noncomputable section
open Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.AB

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def logD (A : Mat) := Real.log A.det.re

private def coordCLM (i j : ι) : Mat →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem smooth_logD {A : Mat} (ha : A.PosDef) : ContDiffAt ℝ ∞ logD A := by
  have hd : ContDiffAt ℝ ∞ (fun X : Mat => X.det) A := by
    have hp (σ : Equiv.Perm ι) (s : Finset ι) :
        ContDiffAt ℝ ∞ (fun X : Mat => ∏ i ∈ s, X (σ i) i) A := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiffAt_const (𝕜:=ℝ) (n:=∞) (x:=A) (c:=(1:ℂ)))
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (coordCLM (σ i) i).contDiff.contDiffAt.mul ih
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hp σ _)
  exact ContDiffAt.log (Complex.reCLM.contDiff.contDiffAt.comp A hd)
    (Complex.pos_iff.mp ha.det_pos).1.ne'

theorem frechet_logD {A B : Mat} (ha : A.PosDef) (hb : B.IsHermitian) :
    fderiv ℝ logD A B = (A⁻¹ * B).trace.re := by
  have hl : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A
  have h := ((smooth_logD ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  exact h.unique (log_line_deriv ha hb)

theorem deriv_hermitian {A : ℝ → Mat} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, (A s).IsHermitian) : (deriv A t).IsHermitian := by
  have he : (fun s => star (A s)) =ᶠ[𝓝 t] A := h
  exact (deriv.star (𝕜:=ℝ) (f:=A) (x:=t)).symm.trans he.deriv_eq

theorem curve_logD {A : ℝ → Mat} (ha : ContDiffAt ℝ ∞ A 0)
    (hp : (A 0).PosDef) (hh : ∀ᶠ s in 𝓝 (0:ℝ), (A s).IsHermitian) :
    deriv (logD ∘ A) 0 = ((A 0)⁻¹ * deriv A 0).trace.re ∧
    deriv (deriv (logD ∘ A)) 0 =
      deriv (deriv (fun t : ℝ => logD (A 0 + t • deriv A 0))) 0 +
      ((A 0)⁻¹ * deriv (deriv A) 0).trace.re := by
  have hd := (ha.differentiableAt (by simp)).hasDerivAt
  have he : ContDiffAt ℝ 1 (deriv A) 0 := ha.derivWithin (by simp)
  have hB := deriv_hermitian hh
  have hC := deriv_hermitian ((eventually_eventually_nhds.mpr hh).mono fun _ h => deriv_hermitian h)
  have hlog := smooth_logD hp
  have hr : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ A s :=
    ((ha.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  have hd2 := Accel.second_chain hlog hr hd (he.differentiableAt one_ne_zero).hasDerivAt
  refine ⟨((hlog.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd).deriv.trans
    (frechet_logD hp hB),?_⟩
  rw [hd2.deriv,Chart.deriv_deriv_line (hlog.of_le (by simp)),frechet_logD hp hC]

theorem curve_diagonal {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    {A : ℝ → Mat} (ha : ContDiffAt ℝ ∞ A 0)
    (h₀ : A 0 = diagonal (fun i => (g i : ℂ)))
    (hh : ∀ᶠ s in 𝓝 (0:ℝ), (A s).IsHermitian) {l : ℝ} (hl : 0 < l) :
    deriv (logD ∘ A) 0 = ∑ i, (g i)⁻¹ * (deriv A 0 i i).re ∧
    (∑ i, (g i)⁻¹ * (deriv (deriv A) 0 i i).re) =
      l * (∑ i, (g i)⁻¹ * G l (g i) g (deriv A 0 i)) + deriv (deriv (logD ∘ A)) 0 := by
  have hp : (A 0).PosDef := h₀.symm ▸ Matrix.PosDef.diagonal
    (fun i => RCLike.ofReal_pos.mpr (hg i))
  have hi : (A 0)⁻¹ = diagonal (fun i => (((g i)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_left_inv
    rw [h₀,diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ (hg i).ne',Complex.ofReal_one]
  have ht (B : Mat) : ((A 0)⁻¹ * B).trace.re = ∑ i, (g i)⁻¹ * (B i i).re := by
    simp only [hi,trace,Complex.re_sum,diag_apply,diagonal_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  obtain ⟨h1,h2⟩ := curve_logD ha hp hh
  refine ⟨h1.trans (ht _),?_⟩
  rw [ht,h₀] at h2
  have hdet : -deriv (deriv (fun t : ℝ => logD (diagonal (fun i => (g i : ℂ)) + t • deriv A 0))) 0 / l =
      ∑ i, (g i)⁻¹ * G l (g i) g (deriv A 0 i) :=
    logdet_second_rows hl hg (deriv_hermitian hh)
  linarith only [h2,(div_eq_iff hl.ne').mp hdet]

end MAKH.AB
