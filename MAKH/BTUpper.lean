module

public import MAKH.BTUpperPSH
public import MAKH.ViscUpperBT
public import MAKH.ViscUpperTests

@[expose] public section
noncomputable section

open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
    {j : E →L[ℝ] E} {ψ q : E → ℝ} {z : E}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 220000

variable [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

/-- Upper-test direction of Corollary 4.3, using the local decreasing
approximation and its actual weak equation in a holomorphic chart. -/
theorem positiveUpper_of_approx (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hF : Continuous F)
    (hlocal : ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
      ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      ∀ v : Fin n → E, BT.Approx j v z r (localPotential E u p + ψ)
        (fun y => Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y)) :
    PositiveUpper n hw hw u F 0 := by
  intro p z hz q hq hm hp
  obtain ⟨r,hr,hs,j,he,ψ,hψ,ha⟩ := hlocal p z hz
  have hz' := mem_closedBall_self (x := z) hr.le
  have hj : ∀ V, j (j V) = -V := by
    rw [← he z hz']
    exact frame_square hJ p hz
  have hj' : inFrame J p =ᶠ[𝓝 z] fun _ => j :=
    (show ∀ᶠ y in 𝓝 z, y ∈ closedBall z r from closedBall_mem_nhds z hr).mono he
  have h₁ := bt_psh p hr hj he hψ hq hp
  have h₂ : IsLocalMax ((localPotential E u p + ψ) - (q + ψ)) z := by
    rw [add_sub_add_right_eq_sub]
    exact hm
  rw [add_zero]
  refine bt_testDensity hd hJ hw p hz hj' ((hψ z hz').1.of_le (by simp))
    (hψ z hz').2 (hq.contDiffAt.of_le (by simp)) _ fun v => ?_
  have hc := bt_chart_density_continuous hF p hs (ψ:=ψ) (fun y hy => (hψ y hy).1) j v
  exact BT.upper_contact (q:=q+ψ) hj (ha v) hc hr h₁.1 h₁.2 h₂

end MAKH.AH
