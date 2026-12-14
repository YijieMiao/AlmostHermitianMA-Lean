module

public import MAKH.BTBlockiTest

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

variable [MeasurableSpace E] [BorelSpace E]

/-- Same local measure for two bounded psh potentials. The background,
spanning frame and measure are common to both potentials in each chart.
A smaller closed ball is used for regularization, so neither occurrence
of the predicate representing the measure can hold by an empty quantifier. -/
def CommonBT (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u φ : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧ UpperSemicontinuous φ ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
    ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
    ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
    (∀ f ∈ ({u,φ} : Set (M → ℝ)),
      BT.LineSubmean j (localPotential E f p + ψ) (ball z r) ∧
      ∃ B : ℝ, ∀ y ∈ ball z r, |(localPotential E f p + ψ) y| ≤ B) ∧
    ∃ v : Fin n → E, BT.SpansComplex j v ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < r → ∃ μ : Measure (ball z ρ),
      BT.Represents j v z ρ (localPotential E u p + ψ) μ ∧
      BT.Represents j v z ρ (localPotential E φ p + ψ) μ

/-- Equality with the measure of a classical comparison potential implies
the positive upper-test property. The log density F is only a pointwise
description of the classical potential. -/
theorem CommonBT.positive_upper (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (h : CommonBT n J ωg u φ) (c : ℝ)
    (hφ : solution n hw hw (fun x => φ x - c) F b) :
    PositiveUpper n hw hw u F b := by
  intro p z hz q hq hm hpos
  obtain ⟨R,hR,hs,j,he,ψ,hψ,hl,v,hv,hrep⟩ := h.2.2 p z hz
  let r := R/2
  have hr := half_pos hR
  have hrR := half_lt_self hR
  have hsub : closedBall z r ⊆ ball z R := closedBall_subset_ball hrR
  have hsub' := hsub.trans ball_subset_closedBall
  obtain ⟨hline,B,hB⟩ := hl u (by simp)
  have hj : ∀ X, j (j X) = -X := by
    rw [← he z (mem_closedBall_self hR.le)]
    exact frame_square hJ p hz
  have hc : UpperSemicontinuousOn (localPotential E u p) (ball z R) :=
    (h.1.upperSemicontinuousOn univ).comp
      ((continuousOn_extChartAt_symm p).mono (ball_subset_closedBall.trans hs))
      (fun _ _ => mem_univ _)
  have hc' : ContinuousOn ψ (ball z R) :=
    fun y hy => (hψ y (ball_subset_closedBall hy)).1.continuousAt.continuousWithinAt
  have hd' := BT.decreasing_of_submean hj (hc.add hc'.upperSemicontinuousOn)
    ⟨B,hB⟩ hline hr hrR
  let f := localPotential E (fun x => φ x - c) p
  have hdf (y) (hy : y ∈ closedBall z r) : ContDiffAt ℝ 2 f y :=
    (potential_smoothOn hφ.1 p (by simp [mfld_simps] :
      (extChartAt I₀ p).target ⊆ (chartAt E p).target)).contDiffAt
        (extChartAt_target_mem_nhds' (hs (hsub' hy)))
  have hcomp (y) (hy : y ∈ closedBall z r) :=
    bt_compensate p (show inFrame J p =ᶠ[𝓝 y] fun _ => j from
      Filter.eventually_of_mem (closedBall_mem_nhds_of_mem (hsub hy)) he)
      ((hψ y (hsub' hy)).1.of_le (by simp)) (hψ y (hsub' hy)).2 (hdf y hy)
  have h₂ (y) (hy : y ∈ closedBall z r) : ContDiffAt ℝ 2 (f+ψ) y :=
    (hdf y hy).add ((hψ y (hsub' hy)).1.of_le (by simp))
  have hp (y) (hy : y ∈ closedBall z r) (X : E) :
      0 ≤ Jet.d2 (f+ψ) y X X + Jet.d2 (f+ψ) y (j X) (j X) := by
    rw [← BT.levi_constant (h₂ y hy) hj,hcomp y hy,← he y (hsub' hy)]
    by_cases hx : X = 0
    · simp [hx]
    exact mul_nonneg (by norm_num) (local_positive hJ hφ p (hs (hsub' hy)) X hx).le
  obtain ⟨μ,h₁,h₃⟩ := hrep r hr hrR
  have h₄ : BT.Represents j v z r (f+ψ) μ := by
    have hh : f + ψ = fun y => (localPotential E φ p + ψ) y - c := by
      funext y
      simp only [f,localPotential,Function.comp_apply,Pi.add_apply]
      ring
    rw [hh]
    exact h₃.translate c
  have ht := bt_psh p hR hj he hψ hq hpos
  have hm' : IsLocalMax ((localPotential E u p + ψ) - (q + ψ)) z := by
    rw [add_sub_add_right_eq_sub]
    exact hm
  have hh := BT.contact_common_measure hj hr h₁ h₄ hd'
    ⟨B,fun y hy => hB y (hsub hy)⟩ h₂ hp ht.1 ht.2 hm'
  have hz' := mem_closedBall_self (x:=z) hR.le
  exact common_test_density hd hJ hw hφ p hz
    (Filter.eventually_of_mem (closedBall_mem_nhds z hR) he)
    ((hψ z hz').1.of_le (by simp)) (hψ z hz').2 (hq.contDiffAt.of_le (by simp)) hv hh

end MAKH.PaperOne
