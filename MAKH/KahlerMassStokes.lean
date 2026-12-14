module

public import MAKH.KahlerMassTransgression
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 180000


open SmoothForm


variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

theorem integral_transgression (A B : SmoothForm I₀ M ℝ 2) (α : SmoothForm I₀ M ℝ 1)
    (ha : mextDerivₗ I₀ 2 A = 0) (hb : mextDerivₗ I₀ 2 B = 0)
    (he : A - B = (1/2:ℝ) • mextDerivₗ I₀ 1 α) (m : ℕ)
    (hd : Module.finrank ℝ E = 2*(m+1))
    (o : TauCeti.Manifold.Orientation I₀ M (Fin (2*(m+1)))) :
    integralTopForm o (A.wedgePow (m+1)).1 = integralTopForm o (B.wedgePow (m+1)).1 := by
  have h := congrArg Subtype.val (transgression A B α ha hb he m)
  simp only [Submodule.coe_sub,Submodule.coe_smul,mextDerivₗ_apply] at h
  have hst : integralTopForm o (mextDeriv (primitive A B α m).1) = 0 :=
    integralTopForm_mextDeriv_eq_zero (n:=2*m+1) o
      ((primitive A B α m).isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact
  have ha' : IsSmoothForm I₀ 0 (A.wedgePow (m+1)).1 :=
    (A.wedgePow (m+1)).isSmoothForm.of_le (by simp)
  have hb' : IsSmoothForm I₀ 0 (B.wedgePow (m+1)).1 :=
    (B.wedgePow (m+1)).isSmoothForm.of_le (by simp)
  apply sub_eq_zero.mp
  let b := Module.finBasisOfFinrankEq ℝ E hd
  rw [← integralTopForm_sub_of_integrable o
    (ha'.integrableTopForm (isClosed_tsupport _).isCompact b)
    (hb'.integrableTopForm (isClosed_tsupport _).isCompact b),h,integralTopForm_smul,hst,mul_zero]

end MAKH.KahlerMass
