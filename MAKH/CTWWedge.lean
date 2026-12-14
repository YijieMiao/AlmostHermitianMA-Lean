module

public import MAKH.CTWKernel

@[expose] public section

/-! Differentiable dependence of scalar evaluations of exterior powers.
This does not require a chosen norm on the exterior algebra. -/

noncomputable section

open ExteriorAlgebra Module Filter
open scoped ContDiff

namespace MAKH.CTW

open Intrinsic Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Expansion in a real basis, with both ordered pairs counted. -/
theorem realWedge_expansion {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X) :
    realWedge A ha = ∑ i, ∑ j, (A (b i) (b j) / 2) •
      (ExteriorAlgebra.ι ℝ (b.coord i) * ExteriorAlgebra.ι ℝ (b.coord j)) := by
  apply (asRealWedge_eq_iff _ ha ?_).mpr
  · intro u v
    simp only [map_sum, map_smul, wedgeEval_two, smul_eq_mul]
    have hrepr (X Y : E) :
        (∑ i, ∑ j, A (b i) (b j) * b.coord i X * b.coord j Y) = A X Y := by
      conv => rhs; rw [← b.sum_repr X, ← b.sum_repr Y]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change A (b j) (b i) * b.repr X j * b.repr Y i = _
      ring
    simp_rw [show ∀ i j, A (b i) (b j) / 2 *
        (b.coord i u * b.coord j v - b.coord j u * b.coord i v) =
        (A (b i) (b j) * b.coord i u * b.coord j v -
         A (b i) (b j) * b.coord i v * b.coord j u) / 2 from fun i j => by ring]
    simp_rw [← Finset.sum_div]
    simp_rw [Finset.sum_sub_distrib]
    change _ = A u v
    rw [hrepr,hrepr,ha v u]
    ring
  · exact Submodule.sum_mem _ (fun _ _ => Submodule.sum_mem _ (fun _ _ =>
      Submodule.smul_mem _ _ (wedgePair_mem _ _)))

/-- Every scalar functional of the k-th exterior power is as regular
as the coefficients. -/
theorem contDiffAt_wedge_power {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {m : ℕ∞ω} (A : X → Tensor E)
    (ha : ∀ y u v, A y u v = -A y v u)
    (hc : ∀ u v, ContDiffAt ℝ m (fun y => A y u v) x) (k : ℕ)
    (L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ) :
    ContDiffAt ℝ m (fun y => L (realWedge (A y) (ha y) ^ k)) x := by
  induction k generalizing L with
  | zero =>
    simp only [pow_zero]
    exact contDiffAt_const
  | succ k ih =>
    let b := Module.finBasis ℝ E
    have h (y : X) :
        L (realWedge (A y) (ha y) ^ (k+1)) =
        ∑ i, ∑ j, (A y (b i) (b j) / 2) *
          (L.comp (LinearMap.mulRight ℝ
            (ExteriorAlgebra.ι ℝ (b.coord i) * ExteriorAlgebra.ι ℝ (b.coord j))))
              (realWedge (A y) (ha y) ^ k) := by
      rw [pow_succ]
      conv => lhs; arg 2; rhs; rw [realWedge_expansion b]
      simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
      rfl
    simp_rw [h]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hc _ _).div_const _).mul (ih _)

end MAKH.CTW
