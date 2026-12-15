module

public import Mathlib.Tactic.Abel
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 260000


open SmoothForm

theorem d_squared {k : ℕ} (α : SmoothForm I₀ M ℝ k) :
    mextDerivₗ I₀ (k+1) (mextDerivₗ I₀ k α) = 0 := by
  apply Subtype.ext
  rw [mextDerivₗ_apply,mextDerivₗ_apply,Submodule.coe_zero]
  funext x
  have hx : extChartAt I₀ x x ∈ interior (extChartAt I₀ x).target :=
    mem_interior_iff_mem_nhds.mpr (extChartAt_target_mem_nhds x)
  have hα : IsSmoothForm I₀ 1 α.1 := α.isSmoothForm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  have hd := (mextDerivₗ I₀ k α).isSmoothForm.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  rw [mextDerivₗ_apply] at hd
  have he : (mextDeriv α.1).inChartAt x =ᶠ[𝓝 (extChartAt I₀ x x)] extDeriv (RoughForm.inChartAt α.1 x) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    exact hα.inChartAt_mextDeriv_eq_extDeriv x hz
  change mextDeriv (mextDeriv α.1) x = 0
  rw [← RoughForm.inChartAt_extChartAt_self (mextDeriv (mextDeriv α.1)) x,
    hd.inChartAt_mextDeriv_eq_extDeriv x hx,he.extDeriv_eq]
  have : IsManifold I₀ (∞ + 1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
  exact extDeriv_extDeriv_apply
    ((α.isSmoothForm.contDiffOn_inChartAt_interior_target x).contDiffAt
      (isOpen_interior.mem_nhds hx)) (by simp)

theorem wedgePow_first (A : SmoothForm I₀ M ℝ 2) : A.wedgePow 1 = A := by
  rw [wedgePow_succ A 0]
  apply Subtype.ext
  ext x v
  let R : SmoothForm I₀ M ℝ 0 := A.wedgePow 0
  change (wedge R A).1 x v = _
  rw [wedge_comm,wedge_apply_zero_right]
  rw [show (-1:ℝ)^(0*2:ℕ) = 1 by rw [Nat.zero_mul,pow_zero],one_smul]
  have he : R.1 x 0 = 1 := by
    unfold R
    rw [wedgePow_apply,ContinuousAlternatingMap.wedgePow_zero_apply]
  rw [he]
  change A.1 x v * 1 = _
  rw [mul_one]

/-- The sum of mixed powers with one factor of the potential differential.
The recursion orders a typical term as B^j ∧ α ∧ A^(m-j). -/
def primitive (A B : SmoothForm I₀ M ℝ 2) (α : SmoothForm I₀ M ℝ 1) : (m : ℕ) → SmoothForm I₀ M ℝ (2*m+1)
  := Nat.rec (motive := fun m => SmoothForm I₀ M ℝ (2*m+1)) α
    (fun m p => wedge p A + wedge (B.wedgePow (m+1)) α)

theorem primitive_succ (A B : SmoothForm I₀ M ℝ 2) (α : SmoothForm I₀ M ℝ 1) (m : ℕ) :
    primitive A B α (m+1) =
      wedge (primitive A B α m) A + wedge (B.wedgePow (m+1)) α := rfl

theorem wedge_closed_right (A : SmoothForm I₀ M ℝ 2) {k : ℕ} (β : SmoothForm I₀ M ℝ k) (ha : mextDerivₗ I₀ 2 A = 0) :
    mextDerivₗ I₀ (k+2) (wedge β A) = wedge (mextDerivₗ I₀ k β) A := by
  have h := mextDerivₗ_wedge β A
  rw [ha,map_zero,map_zero,smul_zero,add_zero] at h
  exact h

theorem closed_power (A : SmoothForm I₀ M ℝ 2) (ha : mextDerivₗ I₀ 2 A = 0) (m : ℕ) :
    mextDerivₗ I₀ (2*(m+1)) (A.wedgePow (m+1)) = 0 := by
  induction m with
  | zero => rw [wedgePow_first]; exact ha
  | succ m ih =>
    rw [wedgePow_succ]
    erw [wedge_closed_right A (A.wedgePow (m+1)) ha,ih,map_zero,LinearMap.zero_apply]

theorem wedge_closed_left (α : SmoothForm I₀ M ℝ 1) {k : ℕ} (β : SmoothForm I₀ M ℝ (2*k)) (hb : mextDerivₗ I₀ (2*k) β = 0) :
    mextDerivₗ I₀ (2*k+1) (wedge β α) = wedge β (mextDerivₗ I₀ 1 α) := by
  have h := mextDerivₗ_wedge β α
  rw [hb,map_zero,LinearMap.zero_apply,map_zero,zero_add,
    (even_two_mul k).neg_one_pow,one_smul] at h
  exact h

theorem transgression (A B : SmoothForm I₀ M ℝ 2) (α : SmoothForm I₀ M ℝ 1)
    (ha : mextDerivₗ I₀ 2 A = 0) (hb : mextDerivₗ I₀ 2 B = 0)
    (he : A - B = (1/2:ℝ) • mextDerivₗ I₀ 1 α) (m : ℕ) :
    A.wedgePow (m+1) - B.wedgePow (m+1) =
      (1/2:ℝ) • mextDerivₗ I₀ (2*m+1) (primitive A B α m) := by
  induction m with
  | zero => rw [wedgePow_first,wedgePow_first]; exact he
  | succ m ih =>
    rw [wedgePow_succ,wedgePow_succ B (m+1),primitive_succ,map_add]
    erw [wedge_closed_right A (primitive A B α m) ha,wedge_closed_left _ _ (closed_power B hb m),smul_add]
    rw [← LinearMap.smul_apply,← map_smul,← ih,← map_smul,← he,
      map_sub,LinearMap.sub_apply,map_sub]
    abel

end MAKH.KahlerMass

