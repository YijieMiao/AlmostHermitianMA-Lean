module

public import MAKH.BTMeasureOverlap
public import MAKH.AlmostChange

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

/-- Compatibility in actual overlapping manifold charts. The two
potentials are assumed only to represent the same background form. -/
theorem chart_overlap (hJ : IsComplexField J₀) (hr : 0 < r)
    (hj : ∀ t ∈ ball z R, inFrame J₀ q₀ t = J)
    (hi : ∀ x ∈ closedBall y r, ∀ᶠ t in 𝓝 x, inFrame J₀ p t = I)
    (hp : closedBall y r ⊆ (extChartAt I₀ p).target)
    (hq : ∀ x ∈ closedBall y r, (extChartAt I₀ p).symm x ∈ (chartAt E q₀).source)
    (hm : MapsTo (changeChart E p q₀) (closedBall y r) (ball z R))
    (hψ : ∀ t ∈ ball z R, ContDiffAt ℝ ∞ ψ t ∧
      ∀ X Y, Chart.complexHessian (fun _ => J) ψ t X Y = inFrameForm ωg q₀ t X Y)
    (hP : ∀ x ∈ closedBall y r, ContDiffAt ℝ ∞ P x ∧
      ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y = inFrameForm ωg p x X Y)
    (hv : SpansComplex J v)
    (h : Approx J v z R (localPotential E φ q₀ + ψ)
      (fun t => Real.exp (F ((extChartAt I₀ q₀).symm t)) * density J v ψ t)) (b : Fin n → E) :
    Approx I b y r (localPotential E φ p + P)
      (fun x => Real.exp (F ((extChartAt I₀ p).symm x)) * density I b P x) := by
  let K := closedBall y r
  let T := (chartAt E p).symm.trans (chartAt E q₀)
  have hT : ⇑T = changeChart E p q₀ := rfl
  have hs : K ⊆ T.source := by
    intro x hx
    have hxp : x ∈ (chartAt E p).target := by simpa [mfld_simps] using hp hx
    exact ⟨hxp,hq x hx⟩
  have htc (x : E) (hx : x ∈ K) : ContDiffAt ℝ ∞ T x :=
    change_smooth p q₀ (hp hx) (hq x hx)
  have hti (x : E) (hx : x ∈ K) : Function.Injective (fderiv ℝ T x) :=
    change_injective p q₀ (hp hx) (hq x hx)
  have htj (x : E) (hx : x ∈ K) :
      ∀ᶠ t in 𝓝 x, ∀ X, fderiv ℝ T t (I X) = J (fderiv ℝ T t X) := by
    filter_upwards [hi x hx,change_near p q₀ (hp hx) (hq x hx),
      (htc x hx).continuousAt (isOpen_ball.mem_nhds (hm hx))] with t ht hw htm
    intro X
    rw [← ht,← hj _ htm,hT]
    exact change_intertwines p q₀ hw.1 hw.2 J₀ X
  have he (x : E) (hx : x ∈ K) (X Y : E) :
      Chart.complexHessian (fun _ => I) P x X Y =
        Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y) := by
    rw [hT,(hP x hx).2,(hψ _ (hm hx)).2]
    exact change_form p q₀ (hp hx) (hq x hx) ωg X Y
  have hy : y ∈ K := mem_closedBall_self hr.le
  have hJ' : ∀ X, J (J X) = -X := by
    rw [← hj _ (hm hy)]
    exact frame_square hJ q₀ (change_target p q₀ (hq y hy))
  have hI' : ∀ X, I (I X) = -X := by
    rw [← (hi _ hy).self_of_nhds]
    exact frame_square hJ p (hp hy)
  have h' := Approx.overlap (T := T) (a := fun t => Real.exp (F ((extChartAt I₀ q₀).symm t)))
    hJ' hI' hv hs hm htc hti htj (fun t ht => (hψ t ht).1) (fun x hx => (hP x hx).1) he h b
  have hsymm (x : E) (hx : x ∈ K) :
      (extChartAt I₀ q₀).symm (T x) = (extChartAt I₀ p).symm x :=
    (change_inverse p q₀ (hp hx) (hq x hx)).self_of_nhds
  apply h'.congr
  · intro x hx
    exact congrArg (fun a => φ a + P x) (hsymm x hx)
  · intro x hx
    exact congrArg (fun a => Real.exp (F a) * density I b P x) (hsymm x hx)

end MAKH.BT
