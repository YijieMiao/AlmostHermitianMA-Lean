module

public import MAKH.BTOverlap

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}
variable {I : E →L[ℝ] E} {T : OpenPartialHomeomorph E E} {p : E} {ψ P a : E → ℝ}

/-- Behavior of the full local Monge–Ampère measure on a chart overlap,
without a prescribed density or absolute continuity. The factor in the
transported test is the frame multiplier divided by the real Jacobian. -/
theorem Represents.overlap {μ : Measure (ball z R)} (h : Represents J v z R (u+ψ) μ)
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hr : 0 < r) (hp : DecreasingPSH J z R (u+ψ))
    (hu : ∃ B : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ B) (b : Fin n → E) :
    DecreasingPSH I p r (u ∘ T + P) ∧
    (∃ B : ℝ, ∀ x ∈ closedBall p r, |(u ∘ T + P) x| ≤ B) ∧
    ∃ ν : Measure (ball p r), Represents I b p r (u ∘ T + P) ν ∧
      ∃ c : E → ℝ, ContinuousOn c (closedBall p r) ∧ (∀ x, 0 ≤ c x) ∧
        (∀ x ∈ closedBall p r, density I b P x = c x * density J v ψ (T x)) ∧
        ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball p r →
          ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
            (∀ x ∈ closedBall p r, G (T x) = g x * c x / |(fderiv ℝ T x).det|) ∧
            (∫ x : ball p r, g x ∂ν) = (∫ y : ball z R, G y ∂μ) := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨l,hl,⟨B,hB⟩,c,hc,hcp,hce,hL⟩ := overlap_data hJ hI hv hK hM hT hi hC hψ hP he hw hu b
  have hbp : DecreasingPSH I p r (u ∘ T + P) := ⟨l,hl⟩
  have hbb : ∃ B : ℝ, ∀ x ∈ closedBall p r, |(u ∘ T + P) x| ≤ B :=
    ⟨B,fun x hx => le_of_tendsto (hl.2.2 x hx).abs (Eventually.of_forall fun j => hB j x hx)⟩
  obtain ⟨ν,hν,_⟩ := exists_unique_measure hI b hr hbp hbb
  refine ⟨hbp,hbb,ν,hν,c,hc,hcp,hce,fun g hg hs => ?_⟩
  obtain ⟨G,hG,hS,hgi,hg',hj,_⟩ := hL g hg hs
  exact ⟨G,hG,hS,hgi,hg',tendsto_nhds_unique (hν.2 l hl g hg hs)
    ((h.2 w hw G hG hS).congr' (Eventually.of_forall hj))⟩

/-- The data outside the closed ball have no effect on the local equation. -/
theorem Approx.congr {w d : E → ℝ} (h : Approx J v z R u f)
    (hu : EqOn u w (closedBall z R)) (hf : EqOn f d (closedBall z R)) :
    Approx J v z R w d := by
  obtain ⟨l,B,hl,ha,hB,ht,hv⟩ := h
  refine ⟨l,B,hl,ha,hB,fun x hx => ?_,fun g hg hs => ?_⟩
  · rw [← hu hx]
    exact ht x hx
  · have he : (∫ x in closedBall z R, g x * f x) = ∫ x in closedBall z R, g x * d x :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => congrArg (g x * ·) (hf hx)
    rw [← he]
    exact hv g hg hs

end MAKH.BT
