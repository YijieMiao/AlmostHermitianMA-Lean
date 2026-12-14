module

public import MAKH.BTMeasure
public import MAKH.BTLineApprox
public import MAKH.BTLineLimit

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {v : Fin n → E} {f : E → ℝ}

/-- Restriction of a weak equation to a smaller ball. Every compactly
supported test on the smaller ball is also supported on the larger one. -/
theorem Approx.shrink (h : Approx J v z R u f) (hr : r ≤ R) :
    Approx J v z r u f := by
  obtain ⟨w,B,hw,ha,hb,ht,hm⟩ := h
  have hs := closedBall_subset_closedBall (x:=z) hr
  refine ⟨w,B,fun k y hy => hw k y (hs hy),fun y hy => ha y (hs hy),
    fun k y hy => hb k y (hs hy),fun y hy => ht y (hs hy),?_⟩
  intro g hg ht'
  have ht'' := ht'.trans (ball_subset_ball hr)
  have he (G : E → ℝ) (ρ : ℝ) (hρ : tsupport g ⊆ ball z ρ) :
      (∫ y in closedBall z ρ, g y * G y) = ∫ y, g y * G y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : g y = 0 := by
      by_contra hh
      exact hy (ball_subset_closedBall (hρ (subset_tsupport g hh)))
    rw [hn,zero_mul]
  have he' (G : E → ℝ) : (∫ y in closedBall z r, g y * G y) =
      ∫ y in closedBall z R, g y * G y := (he G _ ht').trans (he G _ ht'').symm
  simp_rw [he']
  exact hm g hg ht''

/-- The measure equation passes to every smaller ball together with the
ordinary circular submean inequalities. -/
theorem submean_and_measures (hJ : ∀ X, J (J X) = -X) (hR : 0 < R)
    (hf : ContinuousOn f (ball z R)) (hp : ∀ x ∈ ball z R, 0 ≤ f x)
    (hb : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B)
    (hd : DecreasingPSH J z R u)
    (hm : Represents J v z R u (weightedVolume z R f)) :
    LineSubmean J u (ball z R) ∧
    ∀ r : ℝ, 0 < r → r < R → Represents J v z r u (weightedVolume z r f) := by
  have h := (approx_iff_measure hJ hR hf hp).mpr ⟨hb,hd,hm⟩
  refine ⟨fun x X hmem => hd.line_submean hJ hb x X
    (fun a ha => ball_subset_closedBall (hmem a ha)),?_⟩
  intro r hr hrR
  have hs := ball_subset_ball (x:=z) hrR.le
  exact ((approx_iff_measure hJ hr (hf.mono hs) (fun y hy => hp y (hs hy))).mp
    (h.shrink hrR.le)).2.2

end MAKH.BT
