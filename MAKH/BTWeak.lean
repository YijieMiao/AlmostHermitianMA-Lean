module

public import MAKH.BTDensity
public import MAKH.BTSmoothPSH
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Local weak equation for a bounded potential. The approximating potentials
decrease pointwise; the density is tested only against fixed continuous
functions compactly supported in the open ball. -/
def Approx (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u f : E → ℝ) : Prop :=
  ∃ (w : ℕ → E → ℝ) (B : ℝ),
    (∀ j, SmoothPSH J (w j) (closedBall z R)) ∧
    (∀ x ∈ closedBall z R, Antitone (fun j => w j x)) ∧
    (∀ j, ∀ x ∈ closedBall z R, |w j x| ≤ B) ∧
    (∀ x ∈ closedBall z R, Tendsto (fun j => w j x) atTop (𝓝 (u x))) ∧
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x * density J v (w j) x) atTop
        (𝓝 (∫ x in closedBall z R, g x * f x))

theorem Approx.bounded (h : Approx J v z R u f) :
    ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B := by
  obtain ⟨w,B,_,_,hb,ht,_⟩ := h
  exact ⟨B,fun x hx => le_of_tendsto (ht x hx).abs (Eventually.of_forall fun j => hb j x hx)⟩

theorem Approx.measurable (h : Approx J v z R u f) :
    AEStronglyMeasurable u (volume.restrict (closedBall z R)) := by
  obtain ⟨w,B,hw,_,_,ht,_⟩ := h
  have hm (j : ℕ) : ContinuousOn (w j) (closedBall z R) :=
    fun x hx => (hw j x hx).1.continuousAt.continuousWithinAt
  exact aestronglyMeasurable_of_tendsto_ae _ (fun j => (hm j).aestronglyMeasurable measurableSet_closedBall)
    ((ae_restrict_mem measurableSet_closedBall).mono ht)

end MAKH.BT
