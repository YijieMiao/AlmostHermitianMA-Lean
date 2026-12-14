module

public import MAKH.SharpLinear
public import MAKH.AscoliHolder
public import MAKH.FrozenChainPDE
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section
noncomputable section
open MAKH.Chart Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v x : E} {t R : ℝ} {u : E → ℝ} {α N : ℝ≥0}

/-- A forward difference in any real direction, without a unit-length
requirement. All uses below explicitly choose positive increments. -/
def quotient (u : E → ℝ) (v : E) (t : ℝ) (x : E) : ℝ :=
  t⁻¹ * (u (x + t • v) - u x)

theorem quotient_limit (hu : DifferentiableAt ℝ u x) (v : E) :
    Tendsto (fun t => quotient u v t x) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) :=
  (hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right

theorem quotient_contDiff (hx : ContDiffAt ℝ 2 u x)
    (hy : ContDiffAt ℝ 2 u (x + t • v)) :
    ContDiffAt ℝ 2 (quotient u v t) x :=
  contDiffAt_const.mul ((hy.comp x (contDiffAt_id.add contDiffAt_const)).sub hx)

theorem quotient_fderiv (hx : DifferentiableAt ℝ u x)
    (hy : DifferentiableAt ℝ u (x + t • v)) :
    fderiv ℝ (quotient u v t) x = t⁻¹ • (fderiv ℝ u (x + t • v) - fderiv ℝ u x) := by
  let g (y : E) := u (y + t • v)
  have hg : DifferentiableAt ℝ g x := hy.comp x (differentiableAt_id.add_const _)
  change fderiv ℝ (t⁻¹ • (g-u)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_sub hg hx,
    show fderiv ℝ g x = fderiv ℝ u (x + t • v) from fderiv_comp_add_right _]

theorem quotient_hessian (hx : ContDiffAt ℝ 2 u x)
    (hy : ContDiffAt ℝ 2 u (x + t • v)) :
    Jet.d2 (quotient u v t) x = t⁻¹ • (Jet.d2 u (x + t • v) - Jet.d2 u x) := by
  let g (y : E) := u (y + t • v)
  have hg : ContDiffAt ℝ 2 g x := hy.comp x (contDiffAt_id.add contDiffAt_const)
  have he := Frozen.remainder_hessian (s:=1) one_pos g u x (by simpa) (by simpa)
  simp only [one_smul,one_pow,div_one] at he
  change Jet.d2 (g-u) x = Jet.d2 g x - Jet.d2 u x at he
  have hs : fderiv ℝ g = fun y => fderiv ℝ u (y + t • v) :=
    funext fun _ => fderiv_comp_add_right _
  have hq : Jet.d2 g x = Jet.d2 u (x + t • v) := by
    rw [Jet.d2,hs,fderiv_comp_add_right]
    rfl
  change Jet.d2 (t⁻¹ • (g-u)) x = _
  rw [Frozen.amplitude_hessian,he,hq]

private theorem diff_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c d : Y} {k C D : ℝ}
    (h₁ : ‖a-c‖ ≤ C * D) (h₂ : ‖b-d‖ ≤ C * D) :
    ‖k • (a-b) - k • (c-d)‖ ≤ ‖k‖*(C+C)*D := by
  rw [← smul_sub,norm_smul,sub_sub_sub_comm]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (norm_nonneg _)).trans_eq (by ring)

theorem holder_quotient {S : Set E} (ho : IsOpen S)
    (hu : ContDiffOn ℝ 2 u S) (h2 : HolderOnWith N α (Jet.d2 u) S)
    {U : Set E} (hs : U ⊆ S) (hshift : ∀ x ∈ U, x + t • v ∈ S) :
    ∃ L : ℝ≥0, HolderOnWith L α (Jet.d2 (quotient u v t)) U := by
  refine ⟨⟨‖t⁻¹‖ * (N + N : ℝ),by positivity⟩,HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  have he (z : E) (hz : z ∈ U) := quotient_hessian
    (ho.contDiffOn_iff.mp hu (hs hz)) (ho.contDiffOn_iff.mp hu (hshift z hz))
  have h₁ := h2.dist_le (hshift x hx) (hshift y hy)
  have h₂ := h2.dist_le (hs hx) (hs hy)
  rw [dist_add_right,dist_eq_norm] at h₁
  rw [dist_eq_norm] at h₂
  rw [he x hx,he y hy,dist_eq_norm]
  exact diff_norm (Y:=E →L[ℝ] E →L[ℝ] ℝ) (a:=Jet.d2 u (x+t • v)) (b:=Jet.d2 u x)
    (c:=Jet.d2 u (y+t • v)) (d:=Jet.d2 u y) (k:=t⁻¹) (C:=N) (D:=dist x y ^ (α:ℝ)) h₁ h₂

end MAKH.Boot
