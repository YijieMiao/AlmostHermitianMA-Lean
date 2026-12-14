module

public import MAKH.TraceForwardChain
public import MAKH.SharpIntrinsicBounds

@[expose] public section
noncomputable section
open Metric Set Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.Frozen

variable {V d ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

/-- The operator norm of the Hessian matrix in an arbitrary orthonormal
basis is bounded by a fixed multiple of the Fréchet norm. -/
theorem matrix_bound (e : OrthonormalBasis d ℝ V) (u : V → ℝ) (z : V) :
    ‖hessian e u z‖ ≤ Sharp.coordCost d * ‖Jet.d2 u z‖ := by
  apply Sharp.entry_norm
  intro i j
  change |Jet.d2 u z (e i) (e j)| ≤ _
  rw [← Real.norm_eq_abs]
  exact ((Jet.d2 u z (e i)).unit_le_opNorm _ (e.norm_eq_one _).le).trans
    ((Jet.d2 u z).unit_le_opNorm _ (e.norm_eq_one _).le)

/-- The affine error can grow linearly in a nonuniform a priori bound H.
Its value at the centre is bounded independently of H. -/
theorem affine_bounds (e : OrthonormalBasis d ℝ V)
    {C K B : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hB : 0 < B)
    {a : V} {r : ℝ} {D : V → Matrix ι ι ℂ}
    {L : V → (V →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℂ}
    (hD : Controlled D (closedBall a r) C) (hL : Controlled L (closedBall a r) C) :
    ∃ U E₀ : ℝ, C ≤ U ∧ 0 ≤ E₀ ∧ ∀ (u : V → ℝ) (H : ℝ), 0 ≤ H →
      (∀ z ∈ closedBall a r, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ closedBall a r, ‖fderiv ℝ u z‖ ≤ K) →
      (∀ z ∈ closedBall a r, ‖Jet.d2 u z‖ ≤ B * (1+H)) →
      let E := fun z ↦ D z + L z (fderiv ℝ u z)
      (∀ z ∈ closedBall a r, ‖E z - 1‖ ≤ E₀) ∧
      (∀ z ∈ closedBall a r, ∀ y ∈ closedBall a r, ‖E z - E y‖ ≤ U * (1+H) * dist z y) ∧
      (∀ z ∈ closedBall a r, ‖hessian e u z‖ ≤ U * (1+H)) := by
  let U := max (C+C*K+C*B) (Sharp.coordCost d * B)
  have hcc : C ≤ C+C*K+C*B :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨U,C+C*K+‖(1:Matrix ι ι ℂ)‖,hcc.trans (le_max_left _ _),by positivity,?_⟩
  intro u H hH hu hg hh E
  have hcf := Sharp.controlled_affine (K := ⟨K,hK⟩) (H := ⟨B*(1+H),by positivity⟩)
    hC.le hD hL hu hg hh
  refine ⟨fun z hz ↦ ?_,fun z hz y hy ↦ ?_,fun z hz ↦ ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact (norm_add_le _ _).trans (add_le_add (hD.1 z hz)
      (((L z).le_opNorm _).trans (mul_le_mul (hL.1 z hz) (hg z hz) (norm_nonneg _) hC.le)))
  · apply (hcf.2 z hz y hy).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    change C+C*K+C*(B*(1+H)) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    nlinarith only [show 0 ≤ (C+C*K)*H by positivity]
  · refine (matrix_bound e u z).trans ((mul_le_mul_of_nonneg_left (hh z hz)
      (Sharp.coordCost_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MAKH.Frozen
