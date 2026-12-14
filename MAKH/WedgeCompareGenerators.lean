module

public import MAKH.WedgeInjective
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
open ExteriorAlgebra ContinuousAlternatingMap
namespace MAKH.ExteriorForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k l : ℕ}

local notation "μ" => ContinuousLinearMap.mul ℝ ℝ

/-- The canonical evaluation equivalence in degree k, including continuity. -/
def forms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) :
    (⋀[ℝ]^k (Module.Dual ℝ E)) ≃ₗ[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (wedgeEquiv E k).trans AlternatingMap.toContinuousAlternatingMap

theorem forms_apply (a : ⋀[ℝ]^k (Module.Dual ℝ E)) (v : Fin k → E) :
    forms E k a v = wedgeEval v a := by
  rw [forms,LinearEquiv.trans_apply,AlternatingMap.coe_toContinuousAlternatingMap,wedgeEquiv_apply]

private def tensor (x : Fin k → Module.Dual ℝ E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap x

private theorem tensor_alt (x : Fin k → Module.Dual ℝ E) :
    (forms E k (exteriorPower.ιMulti ℝ k x)).toAlternatingMap = (tensor x).alternatization := by
  apply AlternatingMap.ext
  intro v
  rw [coe_toAlternatingMap, forms_apply, exteriorPower.ιMulti_apply_coe, wedgeEval_multi,
    ← Matrix.det_transpose, Matrix.det_apply, MultilinearMap.alternatization_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem tensor_mul (x : Fin k → Module.Dual ℝ E) (y : Fin l → Module.Dual ℝ E) :
    (pairingLinear μ).compMultilinearMap
      (((tensor x).domCoprod (tensor y)).domDomCongr finSumFinEquiv) =
      tensor (Fin.append x y) := by
  apply MultilinearMap.ext
  intro v
  simp [tensor, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- The factorials in the paired wedge cancel on alternating products.
Both normalizations evaluate the concatenated tuple by its determinant. -/
theorem paired_generators (x : Fin k → Module.Dual ℝ E) (y : Fin l → Module.Dual ℝ E)
    (v : Fin (k+l) → E) :
    pairedWedge μ (μ).continuous₂ (forms E k (exteriorPower.ιMulti ℝ k x))
      (forms E l (exteriorPower.ιMulti ℝ l y)) v =
      wedgeEval v (ιMulti ℝ k x * ιMulti ℝ l y) := by
  have h := pairedWedge_toAlternatingMap_of_eq_alternatization μ (μ).continuous₂
    (tensor_alt x) (tensor_alt y)
  rw [tensor_mul, ← tensor_alt] at h
  have he := DFunLike.congr_fun h v
  rw [ιMulti_mul_ιMulti]
  simpa only [coe_toAlternatingMap,forms_apply,exteriorPower.ιMulti_apply_coe] using he

end MAKH.ExteriorForms
