module

public import MAKH.KahlerMassStokes
public import MAKH.KahlerMassApplication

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
set_option maxHeartbeats 360000


variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
variable [FiniteDimensional ℝ E] {n : ℕ}

def mass (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (F : M → ℝ) : ℝ :=
  integralTopForm (orientation hd hj hw) (fun x => Real.exp (F x) • ((back hw).wedgePow n).1 x)

/-- The stated equality of masses with the orientation induced by ω^n. -/
def Balanced (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  mass hd hj hw F = integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1

theorem mass_shift (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (F : M → ℝ) (r : ℝ) :
    mass hd hj hw (fun x => F x + r) = Real.exp r * mass hd hj hw F := by
  unfold mass
  rw [← integralTopForm_smul]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_smul,Real.exp_add,mul_comm (Real.exp (F x))]

variable [T2Space M] [CompactSpace M]

theorem mass_smooth_solution (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hi : NijenhuisZero J)
    (hw : IsPositiveForm J ωg) (hcl : Closed ωg)
    {F : M → ℝ} {b : ℝ} (hc : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hs : solution n hw hw φ F b) (hn : 0 < n) :
    mass hd hj hw (fun x => F x + b) =
      integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ m =>
    rw [mass,← solution_power hj hi hw hc hs]
    exact integral_transgression _ _ _ (perturb_closed hj hw hcl hc) (back_closed hw hcl)
      (perturb_sub hj hw hc) m hd _


omit [T2Space M] in
theorem mass_strict_mono [Nonempty M] (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    {F G : M → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hlt : ∀ x, F x < G x) : mass hd hj hw F < mass hd hj hw G := by
  have : NeZero (2*n) := ⟨by omega⟩
  let o := orientation hd hj hw
  let β := ((back hw).wedgePow n).1
  let u : RoughForm I₀ M ℝ (2*n) := fun x => Real.exp (G x) • β x
  let v : RoughForm I₀ M ℝ (2*n) := fun x => Real.exp (F x) • β x
  have hc : IsSmoothForm I₀ 0 β := ((back hw).wedgePow n).isSmoothForm.of_le (by simp)
  have hu : IsSmoothForm I₀ 0 u := hc.fun_smul (contMDiff_zero_iff.mpr hg.rexp)
  have hv : IsSmoothForm I₀ 0 v := hc.fun_smul (contMDiff_zero_iff.mpr hf.rexp)
  have hsub : IsSmoothForm I₀ 0 (u - v) := by
    rw [sub_eq_add_neg]
    exact hu.add hv.neg
  have hpos (x : M) (c : Module.Basis (Fin (2*n)) ℝ (TangentSpace I₀ x))
      (ho : c.orientation = o.orientationAt x) : 0 < (u - v) x c := by
    change 0 < Real.exp (G x) * β x c - Real.exp (F x) * β x c
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (hlt x))
      (oriented hd hj hw x c ho))
  let b := Module.finBasisOfFinrankEq ℝ E hd
  change integralTopForm o v < integralTopForm o u
  rw [← sub_pos,← integralTopForm_sub_of_integrable o
    (hu.integrableTopForm (isClosed_tsupport _).isCompact b)
    (hv.integrableTopForm (isClosed_tsupport _).isCompact b)]
  apply integralTopForm_pos o hsub (isClosed_tsupport _).isCompact
    (fun x c ho => (hpos x c ho).le)
  let x := Classical.arbitrary M
  let c : Module.Basis (Fin (2*n)) ℝ (TangentSpace I₀ x) := b.adjustToOrientation (o.orientationAt x)
  have ho : c.orientation = o.orientationAt x := b.orientation_adjustToOrientation _
  exact ⟨x,c,ho,hpos x c ho⟩

end MAKH.KahlerMass
