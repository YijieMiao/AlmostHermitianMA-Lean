module

public import MAKH.BTUpper
public import MAKH.BTWeakEquation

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
set_option maxHeartbeats 900000

variable [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

/-- One spanning complex frame, a bounded potential and the decreasing
definition of the weak equation suffice. The bound on the approximating
sequence and all other frame formulas are derived. -/
theorem positiveUpper_of_weak (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hF : Continuous F)
    (hlocal : ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
      ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      BT.DecreasingPSH j z r (localPotential E u p + ψ) ∧
      (∃ B : ℝ, ∀ y ∈ closedBall z r, |(localPotential E u p + ψ) y| ≤ B) ∧
      ∃ v : Fin n → E, BT.SpansComplex j v ∧
      BT.WeakEquation j v z r (localPotential E u p + ψ)
        (fun y => Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y)) :
    PositiveUpper n hw hw u F 0 := by
  refine positiveUpper_of_approx hd hJ hw hF ?_
  intro p z hz
  obtain ⟨r,hr,hs,j,he,ψ,hψ,hp,hb,v,hv,h⟩ := hlocal p z hz
  have hj : ∀ V, j (j V) = -V := by
    rw [← he z (mem_closedBall_self hr.le)]
    exact frame_square hJ p hz
  refine ⟨r,hr,hs,j,he,ψ,hψ,fun b => ?_⟩
  exact (h.change_frame (a:=fun y => Real.exp (F ((extChartAt I₀ p).symm y))) (ψ:=ψ) hj hv b).approx hp hb

end MAKH.AH
