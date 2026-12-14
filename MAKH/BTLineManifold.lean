module

public import MAKH.BTLineMeasure
public import MAKH.MainKahlerMeasure
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

/-- Plurisubharmonicity by the circular submean inequality on the complex
lines in each potential chart. The measure identity is imposed on every
relatively compact concentric ball, where regularization applies. -/
def BoundedLineBT (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u F : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
    ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
    ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
    BT.LineSubmean j (localPotential E u p + ψ) (ball z r) ∧
    (∃ B : ℝ, ∀ y ∈ ball z r, |(localPotential E u p + ψ) y| ≤ B) ∧
    ∃ v : Fin n → E, BT.SpansComplex j v ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < r →
      BT.Represents j v z ρ (localPotential E u p + ψ)
        (BT.weightedVolume z ρ (fun y =>
          Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y))

/-- The descending definition and the line-submean definition are
equivalent on actual potential charts, with identical local densities. -/
theorem boundedLineBT_iff (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) : BoundedLineBT n J ωg u F ↔ BoundedBT n J ωg u F := by
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu,fun p z hz => ?_⟩
    obtain ⟨r,hr,hs,j,he,ψ,hψ,hsub,⟨B,hB⟩,v,hv,hm⟩ := h p z hz
    have hj : ∀ X, j (j X) = -X := by
      rw [← he z (mem_closedBall_self hr.le)]
      exact frame_square hJ p hz
    have hc : UpperSemicontinuousOn (localPotential E u p) (ball z r) :=
      (hu.upperSemicontinuousOn univ).comp
        ((continuousOn_extChartAt_symm p).mono (ball_subset_closedBall.trans hs))
        (fun _ _ => mem_univ _)
    have hc' : ContinuousOn ψ (ball z r) :=
      fun y hy => (hψ y (ball_subset_closedBall hy)).1.continuousAt.continuousWithinAt
    have h₁ := half_pos hr
    have h₂ := half_lt_self hr
    have ht := closedBall_subset_ball (x:=z) h₂
    have ht' := ht.trans ball_subset_closedBall
    have hd := BT.decreasing_of_submean hj (hc.add hc'.upperSemicontinuousOn)
      ⟨B,hB⟩ hsub h₁ h₂
    exact ⟨r/2,h₁,ht'.trans hs,j,fun y hy => he y (ht' hy),ψ,
      fun y hy => hψ y (ht' hy),hd,⟨B,fun y hy => hB y (ht hy)⟩,v,hv,hm _ h₁ h₂⟩
  · rintro ⟨hu,h⟩
    refine ⟨hu,fun p z hz => ?_⟩
    obtain ⟨r,hr,hs,j,he,ψ,hψ,hd,hb,v,hv,hm⟩ := h p z hz
    have hj : ∀ X, j (j X) = -X := by
      rw [← he z (mem_closedBall_self hr.le)]
      exact frame_square hJ p hz
    have hpsh : BT.SmoothPSH j ψ (closedBall z r) := by
      refine fun y hy => ⟨(hψ y hy).1,fun X => ?_⟩
      rw [← BT.levi_constant ((hψ y hy).1.of_le (by simp)) hj,(hψ y hy).2]
      by_cases hx : X = 0
      · simp [hx]
      have hpos := inFrameForm_positive hw p (hs hy) X hx
      rw [he y hy] at hpos
      exact mul_nonneg (by norm_num) hpos.le
    have hc := (bt_chart_density_continuous hF p hs (fun y hy => (hψ y hy).1) j v).mono
      ball_subset_closedBall
    obtain ⟨hsub,hrep⟩ := BT.submean_and_measures hj hr hc
      (fun y hy => mul_nonneg (Real.exp_pos _).le (hpsh.nonneg hj v y (ball_subset_closedBall hy)))
      hb hd hm
    obtain ⟨B,hB⟩ := hb
    exact ⟨r,hr,hs,j,he,ψ,hψ,hsub,⟨B,fun y hy => hB y (ball_subset_closedBall hy)⟩,v,hv,hrep⟩

end MAKH.PaperOne
