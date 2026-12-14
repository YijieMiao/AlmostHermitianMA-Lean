module

public import MAKH.KahlerMassIntegrable
public import MAKH.KahlerMassTransgression
public import MAKH.WedgeCompare
public import MAKH.WedgeOrientation

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 300000


variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
variable {n : ℕ}

def back (hw : IsPositiveForm J ωg) : SmoothForm I₀ M ℝ 2 :=
  ⟨background ωg,(background_smooth hw).mem_smoothBundleForms⟩

def differential (hj : IsComplexField J) (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    SmoothForm I₀ M ℝ 1 :=
  ⟨dC J φ,(dC_smooth (r:=∞) hj (by simpa using hc) (by simp) le_rfl).mem_smoothBundleForms⟩

def perturb (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) : SmoothForm I₀ M ℝ 2 :=
  back hw + (1/2:ℝ) • mextDerivₗ I₀ 1 (differential hj hc)

theorem perturb_coe (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    (perturb hj hw hc).1 = deformed ωg J φ := by
  rw [perturb,Submodule.coe_add,Submodule.coe_smul,mextDerivₗ_apply]
  rfl

theorem back_closed (hw : IsPositiveForm J ωg) (hcl : Closed ωg) :
    mextDerivₗ I₀ 2 (back hw) = 0 := by
  apply Subtype.ext
  rw [mextDerivₗ_apply]
  exact hcl

theorem perturb_closed (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hcl : Closed ωg) (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    mextDerivₗ I₀ 2 (perturb hj hw hc) = 0 := by
  rw [perturb,map_add,back_closed hw hcl,map_smul,d_squared,smul_zero,zero_add]

theorem perturb_sub (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) :
    perturb hj hw hc - back hw = (1/2:ℝ) • mextDerivₗ I₀ 1 (differential hj hc) :=
  add_sub_cancel_left _ _

theorem exact_difference (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hcl : Closed ωg) (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (m : ℕ) :
    ((perturb hj hw hc).wedgePow (m+1)).1 - ((back hw).wedgePow (m+1)).1 =
      (1/2:ℝ) • mextDeriv (primitive (perturb hj hw hc) (back hw) (differential hj hc) m).1 := by
  have h := congrArg Subtype.val (transgression _ _ _ (perturb_closed hj hw hcl hc)
    (back_closed hw hcl) (perturb_sub hj hw hc) m)
  simpa only [Submodule.coe_sub,Submodule.coe_smul,mextDerivₗ_apply] using h

variable [FiniteDimensional ℝ E]

theorem solution_power (hj : IsComplexField J) (hi : NijenhuisZero J)
    (hw : IsPositiveForm J ωg) {F : M → ℝ} {b : ℝ}
    (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hs : solution n hw hw φ F b) :
    ((perturb hj hw hc).wedgePow n).1 =
      (fun x => Real.exp (F x + b) • ((back hw).wedgePow n).1 x) := by
  funext x
  rw [SmoothForm.wedgePow_apply,SmoothForm.wedgePow_apply,perturb_coe]
  change (deformed ωg J φ x).wedgePow n =
    Real.exp (F x + b) • (background ωg x).wedgePow n
  exact wedgePow_of_realWedge (deformed_apply hj hi hw hs.1 x) (background_at_center hw x)
    (hs.2.2.2 x)

theorem volume_nonzero (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (x : M) : ((back hw).wedgePow n).1 x ≠ 0 := by
  rw [SmoothForm.wedgePow_apply]
  change (background ωg x).wedgePow n ≠ 0
  apply wedgePow_ne_zero_of_realWedge (ht:=center_skew hw x) (background_at_center hw x)
  intro hz
  have hu := volume_ratio _ (frame_square hj x (mem_extChartAt_target x))
    hd _ _ (center_skew hw x) (center_type hw x) (center_positive hw x)
    (center_skew hw x) (center_type hw x) (center_positive hw x)
  have h (a : ℝ) : realWedge (atCenter ωg x) (center_skew hw x) ^ n =
      Real.exp a • realWedge (atCenter ωg x) (center_skew hw x) ^ n := by rw [hz,smul_zero]
  exact zero_ne_one (hu.unique (h 0) (h 1))

def orientation (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) : TauCeti.Manifold.Orientation I₀ M (Fin (2*n)) :=
  (exists_orientation (((back hw).wedgePow n).isSmoothForm.of_le (by simp))
    hd (volume_nonzero hd hj hw)).choose

theorem oriented (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (x : M)
    (c : Module.Basis (Fin (2*n)) ℝ (TangentSpace I₀ x))
    (ho : c.orientation = (orientation hd hj hw).orientationAt x) :
    0 < ((back hw).wedgePow n).1 x c :=
  (exists_orientation (((back hw).wedgePow n).isSmoothForm.of_le (by simp))
    hd (volume_nonzero hd hj hw)).choose_spec x c ho

end MAKH.KahlerMass
