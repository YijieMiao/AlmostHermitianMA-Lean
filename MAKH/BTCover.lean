module

public import MAKH.BTChartOverlap

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Bundle MAKH.AH MAKH.Intrinsic MAKH.Strong
open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J₀ : EndField E M} {ωg : TwoField E M} {p q₀ : M} {y : E} {I : E →L[ℝ] E}
    {ψ P : E → ℝ} {φ F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem SpansComplex.preimage (hv : SpansComplex J v) (L : E →L[ℝ] E)
    (hi : Function.Injective L) (hL : ∀ X, L (I X) = J (L X)) :
    ∃ b : Fin n → E, SpansComplex I b := by
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  choose b hb using fun i => hs (v i)
  refine ⟨b,fun X => ?_⟩
  obtain ⟨a,ha⟩ := hv (L X)
  refine ⟨a,hi ?_⟩
  simpa only [realize,map_add,map_sum,map_smul,hL,hb] using
    (show realize J v a = L X from ha)

/-- One chart, one admissible potential, one spanning frame and one
regularization suffice near the specified manifold point. -/
def CoverAt (n : ℕ) (J₀ : EndField E M) (ωg : TwoField E M) (φ F : M → ℝ) (m : M) : Prop :=
  ∃ q₀ : M, m ∈ (chartAt E q₀).source ∧
    ∃ z : E, ∃ R : ℝ, extChartAt I₀ q₀ m ∈ ball z R ∧
      closedBall z R ⊆ (extChartAt I₀ q₀).target ∧
      ∃ J : E →L[ℝ] E, (∀ t ∈ closedBall z R, inFrame J₀ q₀ t = J) ∧
      ∃ ψ : E → ℝ, (∀ t ∈ closedBall z R, ContDiffAt ℝ ∞ ψ t ∧
        ∀ X Y, Chart.complexHessian (fun _ => J) ψ t X Y = inFrameForm ωg q₀ t X Y) ∧
      ∃ v : Fin n → E, SpansComplex J v ∧
      Approx J v z R (localPotential E φ q₀ + ψ)
        (fun t => Real.exp (F ((extChartAt I₀ q₀).symm t)) * density J v ψ t)

/-- One local witness controls every compatible chart and every smooth
local potential there, after restricting to an interior overlap ball.
The radius is independent of the choice of the new frame. -/
theorem CoverAt.at_chart (hJ : IsComplexField J₀)
    (hy : y ∈ (extChartAt I₀ p).target)
    (h : CoverAt n J₀ ωg φ F ((extChartAt I₀ p).symm y))
    (hr : 0 < r) (hp : closedBall y r ⊆ (extChartAt I₀ p).target)
    (hi : ∀ x ∈ closedBall y r, inFrame J₀ p x = I)
    (hP : ∀ x ∈ closedBall y r, ContDiffAt ℝ ∞ P x ∧
      ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y = inFrameForm ωg p x X Y) :
    (∃ b : Fin n → E, SpansComplex I b) ∧
    ∃ δ : ℝ, 0 < δ ∧ closedBall y δ ⊆ ball y r ∧ ∀ b : Fin n → E,
      Approx I b y δ (localPotential E φ p + P)
        (fun x => Real.exp (F ((extChartAt I₀ p).symm x)) * density I b P x) := by
  obtain ⟨q₀,hq,z,R,hz,_,J,hj,ψ,hψ,v,hv,ha⟩ := h
  have hmem : changeChart E p q₀ y ∈ ball z R := hz
  have he (X : E) : fderiv ℝ (changeChart E p q₀) y (I X) =
      J (fderiv ℝ (changeChart E p q₀) y X) := by
    rw [← hi y (mem_closedBall_self hr.le),← hj _ (ball_subset_closedBall hmem)]
    exact change_intertwines p q₀ hy hq J₀ X
  refine ⟨hv.preimage _ (change_injective p q₀ hy hq) he,?_⟩
  have hloc : ∀ᶠ x in 𝓝 y, x ∈ ball y r ∧
      (extChartAt I₀ p).symm x ∈ (chartAt E q₀).source ∧ changeChart E p q₀ x ∈ ball z R := by
    filter_upwards [ball_mem_nhds y hr, change_near p q₀ hy hq,
      (change_smooth p q₀ hy hq).continuousAt (isOpen_ball.mem_nhds hmem)] with x hx ht hb
    exact ⟨hx,ht.2,hb⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hloc
  have hsmall {x} (hx : x ∈ closedBall y δ) : x ∈ closedBall y r :=
    ball_subset_closedBall (hs hx).1
  refine ⟨δ,hδ,fun _ hx => (hs hx).1,fun b => ?_⟩
  exact chart_overlap hJ hδ (fun t ht => hj t (ball_subset_closedBall ht))
    (fun _ hx => eventually_of_mem (isOpen_ball.mem_nhds (hs hx).1)
      fun t ht => hi t (ball_subset_closedBall ht)) (fun _ hx => hp (hsmall hx))
    (fun _ hx => (hs hx).2.1) (fun _ hx => (hs hx).2.2)
    (fun t ht => hψ t (ball_subset_closedBall ht)) (fun x hx => hP x (hsmall hx)) hv ha b

end MAKH.BT
