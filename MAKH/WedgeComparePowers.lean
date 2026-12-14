module

public import MAKH.WedgeCompareProduct

@[expose] public section
noncomputable section
open ExteriorAlgebra ContinuousAlternatingMap
namespace MAKH.ExteriorForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k l : ℕ}

local notation "μ" => ContinuousLinearMap.mul ℝ ℝ

omit [FiniteDimensional ℝ E] in
/-- A homogeneous power has its expected degree, including degree zero. -/
theorem homogeneous_power {a : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (n : ℕ) :
    a ^ n ∈ ⋀[ℝ]^(k*n) (Module.Dual ℝ E) := by
  unfold ExteriorAlgebra.exteriorPower
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ ha n

omit [FiniteDimensional ℝ E] in
private theorem zero_eval (v : Fin 0 → E) : (1:ℝ) = wedgeEval v 1 := by
  have h := wedgeEval_multi v (fun i : Fin 0 => Fin.elim0 i)
  simpa only [ιMulti_zero_apply, Matrix.det_isEmpty] using h.symm

/-- The pairing defining real exterior forms intertwines all powers. -/
theorem forms_pow (a : ⋀[ℝ]^k (Module.Dual ℝ E)) (n : ℕ) :
    (forms E k a).wedgePow n = forms E (k*n) ⟨a.val^n,homogeneous_power a.property n⟩ := by
  induction n with
  | zero =>
    ext v
    rw [forms_apply]
    refine (wedgePow_zero_apply (forms E k a) v).trans ?_
    change (1:ℝ) = wedgeEval v (a.val ^ 0)
    rw [pow_zero]
    exact zero_eval v
  | succ n ih =>
    rw [wedgePow_succ,ih]
    ext v
    rw [paired_eval,forms_apply]
    exact congrArg (wedgeEval v) (pow_succ a.val n).symm

/-- The equivalence also reflects proportionality. -/
theorem wedgePow_eq_iff (a b : ⋀[ℝ]^k (Module.Dual ℝ E)) (n : ℕ) (c : ℝ) :
    (forms E k a).wedgePow n = c • (forms E k b).wedgePow n ↔ a.val^n = c • b.val^n := by
  rw [forms_pow,forms_pow,← map_smul,(forms E (k*n)).injective.eq_iff]
  exact Subtype.ext_iff

end MAKH.ExteriorForms
