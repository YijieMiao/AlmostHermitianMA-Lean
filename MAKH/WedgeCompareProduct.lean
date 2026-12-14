module

public import MAKH.WedgeCompareGenerators

@[expose] public section
noncomputable section
open ExteriorAlgebra ContinuousAlternatingMap
namespace MAKH.ExteriorForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k l : ℕ}

local notation "μ" => ContinuousLinearMap.mul ℝ ℝ

/-- Multiplication in the exterior algebra of real covectors agrees
with the normalized alternating product in every pair of degrees. -/
theorem paired_eval (a : ⋀[ℝ]^k (Module.Dual ℝ E)) (b : ⋀[ℝ]^l (Module.Dual ℝ E))
    (v : Fin (k+l) → E) :
    pairedWedge μ (μ).continuous₂ (forms E k a) (forms E l b) v =
      wedgeEval v (a.val * b.val) := by
  have ha : a ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,rfl⟩ := ha
    have hb : b ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ l)) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨y,rfl⟩ := hb
      exact paired_generators x y v
    | zero => simp only [_root_.map_zero,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,pairedWedge_zero_right,Submodule.coe_zero,mul_zero]
    | add a b _ _ ha hb =>
      rw [map_add,pairedWedge_add_right,Submodule.coe_add,mul_add,map_add,← ha,← hb]
      rfl
    | smul c a _ ha =>
      rw [map_smul,pairedWedge_smul_right,Submodule.coe_smul,mul_smul_comm,map_smul,← ha]
      rfl
  | zero => simp only [_root_.map_zero,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,pairedWedge_zero_left,Submodule.coe_zero,zero_mul]
  | add a b _ _ ha hb =>
    rw [map_add,pairedWedge_add_left,Submodule.coe_add,add_mul,map_add,← ha,← hb]
    rfl
  | smul c a _ ha =>
    rw [map_smul,pairedWedge_smul_left,Submodule.coe_smul,smul_mul_assoc,map_smul,← ha]
    rfl

end MAKH.ExteriorForms
