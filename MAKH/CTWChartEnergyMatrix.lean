module

public import MAKH.CTWKernel

@[expose] public section
noncomputable section
open Module Matrix Filter Topology
open scoped ContDiff
namespace MAKH.CTW
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d ι : Type*} [Fintype d] [Fintype ι]

/-- A sum of directional second derivatives along a real basis gives a
strictly positive definite symbol in every other real basis. -/
theorem symbol_of_basis (w : Basis ι ℝ F) (e : Basis d ℝ F) :
    ∃ a : Matrix d d ℝ, a.PosDef ∧ ∀ H : F →L[ℝ] F →L[ℝ] ℝ,
      (∑ k, H (w k) (w k)) = ∑ i, ∑ j, a i j * H (e i) (e j) := by
  classical
  let D : Matrix ι d ℝ := Matrix.of fun k i => e.repr (w k) i
  let f (x : d → ℝ) := ∑ i, x i • e.dualBasis i
  have hf (x : d → ℝ) (k : ι) : f x (w k) = (D *ᵥ x) k := by
    simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Basis.dualBasis_apply,mulVec,dotProduct,D,Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have he (x : d → ℝ) (i : d) : f x (e i) = x i := by
    simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,Basis.dualBasis_apply_self,smul_eq_mul]
    simp
  have hinj : Function.Injective D.mulVec := by
    intro x y h
    have hxy : f x = f y := w.ext fun k => (hf x k).trans ((congrFun h k).trans (hf y k).symm)
    funext i
    rw [← he x i,← he y i,hxy]
  refine ⟨Dᴴ * D, Matrix.PosDef.conjTranspose_mul_self D hinj,?_⟩
  intro H
  have hx (k : ι) :
      H (w k) (w k) = ∑ i, ∑ j, D k i * D k j * H (e i) (e j) := by
    have h : ∑ i, D k i • e i = w k := e.sum_repr _
    calc
      _ = H (∑ i, D k i • e i) (∑ i, D k i • e i) := by rw [h]
      _ = _ := by
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp only [hx, Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

end MAKH.CTW

