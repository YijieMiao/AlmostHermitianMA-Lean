module

public import MAKH.CTWRealPDE
public import MAKH.DifferenceCoefficientsHolder

@[expose] public section
noncomputable section
open Metric Set Matrix Filter Topology TauCeti.PDE
open scoped NNReal ContDiff RealInnerProductSpace
namespace MAKH.Boot

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}
local notation "ι" => Fin (m + 1)
local notation "X" => EuclideanSpace ℝ (Fin (m + 1))
local notation "b" => EuclideanSpace.basisFun (Fin (m + 1)) ℝ

set_option maxHeartbeats 1600000

/-- A rank-one increment in the Hessian component only. -/
def tensorEntry (Z : Type) [Zero Z] (v w : X) : Data X Z :=
  (0,0,(innerSL ℝ v).smulRight (innerSL ℝ w))

/-- Principal matrix of a differential in the order of the Hessian indices. -/
def coeff (L : Data X Z →L[ℝ] ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => L (tensorEntry Z (b i) (b j))

omit [NormedSpace ℝ Z] in
theorem tensor_norm (v w : X) : ‖tensorEntry Z v w‖ = ‖v‖ * ‖w‖ := by
  simp [tensorEntry,Prod.norm_def,ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm,max_eq_right (show 0 ≤ ‖v‖ * ‖w‖ by positivity)]

theorem tensor_decomposition (H : X →L[ℝ] X →L[ℝ] ℝ) :
    ∑ i, ∑ j, H (b i) (b j) • tensorEntry Z (b i) (b j) = (0,0,H) := by
  simp only [tensorEntry,Prod.smul_mk,smul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum,Prod.snd_sum]
  simp only [Prod.snd_sum]
  ext v w
  conv_rhs => rw [← (b).sum_repr' v,← (b).sum_repr' w]
  simp only [sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,map_sum,map_smul,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Matrix representation of the differential on arbitrary bilinear forms.
Symmetry of neither the argument nor the matrix is required. -/
theorem coeff_bilinear (L : Data X Z →L[ℝ] ℝ) (H : X →L[ℝ] X →L[ℝ] ℝ) :
    Sharp.pair (coeff L) (Matrix.of (fun i j => H (b i) (b j))) = L (0,0,H) := by
  rw [← tensor_decomposition (Z:=Z) H]
  simp only [Sharp.pair,coeff,of_apply,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem coeff_pair (L : Data X Z →L[ℝ] ℝ) (u : X → ℝ) (x : X) :
    Sharp.pair (coeff L) (Sharp.N u x) = L (0,0,fderiv ℝ (fderiv ℝ u) x) := by
  simpa only [Sharp.N,Frozen.hessian,EuclideanSpace.basisFun_apply] using coeff_bilinear L (fderiv ℝ (fderiv ℝ u) x)

theorem coeff_dot (L : Data X Z →L[ℝ] ℝ) (v w : X) :
    v.ofLp ⬝ᵥ (coeff L *ᵥ w.ofLp) = L (tensorEntry Z v w) := by
  unfold tensorEntry
  rw [← coeff_bilinear]
  simp only [Sharp.pair,dotProduct,mulVec,ContinuousLinearMap.smulRight_apply,
    smul_apply,innerSL_apply_apply,EuclideanSpace.inner_basisFun_real,of_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end MAKH.Boot
