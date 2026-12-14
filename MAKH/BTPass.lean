module

public import MAKH.BTContact
public import MAKH.BTWeights

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Weighted weak comparison on a smaller closed ball. The weak convergence
has fixed continuous tests only. The error eⱼ is controlled by a telescoping
energy for the approximants before j is sent to infinity. -/
theorem pass_comparison {w d : ℕ → E → ℝ} {g : E → ℝ} (hr : 0 < r) (hr' : r < R)
    (hw : ∀ j, ContinuousOn (w j) (closedBall z r))
    (ha : ∀ x ∈ closedBall z r, Antitone (fun j => w j x))
    {B : ℝ} (hb : ∀ j, ∀ x ∈ closedBall z r, |w j x| ≤ B)
    (ht : ∀ x ∈ closedBall z r, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hd : ∀ k, ContinuousOn (d k) (closedBall z r))
    (hpos : ∀ k, ∀ x ∈ closedBall z r, 0 ≤ d k x)
    (hweak : ∀ b : E → ℝ, Continuous b → tsupport b ⊆ ball z R →
      Tendsto (fun k => ∫ x in closedBall z R, b x * d k x) atTop
        (𝓝 (∫ x in closedBall z R, b x * f x)))
    (hf : ContinuousOn f (closedBall z r))
    (hq : ContinuousOn q (closedBall z r))
    (hg : ContinuousOn g (closedBall z r))
    (hlt : ∀ x ∈ sphere z r, u x < q x)
    (hcomp : ∀ j, (∀ x ∈ sphere z r, w j x < q x) →
      (∫ x in closedBall z r, (max (w j x - q x) 0)^2 * d j x) ≤
        (∫ x in closedBall z r, (max (w j x - q x) 0)^2 * g x))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ j k, j ≤ k → (∫ x in closedBall z r, (w j x - w k x) * d k x) ≤ e j) :
    (∫ x in closedBall z r, (max (u x - q x) 0)^2 * f x) ≤
      ∫ x in closedBall z r, (max (u x - q x) 0)^2 * g x := by
  let K := closedBall z r
  have hc : IsCompact K := isCompact_closedBall _ _
  have hs : sphere z r ⊆ K := sphere_subset_closedBall
  have hx := boundary_strict (fun j => (hw j).mono hs) (hq.mono hs)
    (fun x h => ha x (hs h)) (fun x h => ht x (hs h)) hlt
  obtain ⟨Q,hQ⟩ := hc.exists_bound_of_continuousOn hq
  let L := 2 * (B+Q)
  have hz := mem_closedBall_self (x := z) hr.le
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (add_nonneg
    ((abs_nonneg _).trans (hb 0 z hz)) ((norm_nonneg _).trans (hQ z hz)))
  let pair (j : ℕ) (a : E → ℝ) := ∫ x in K, (max (w j x - q x) 0)^2 * a x
  let G := ∫ x in K, (max (u x - q x) 0)^2 * g x
  have hg' : Tendsto (fun k => pair k g) atTop (𝓝 G) :=
    weights_tendsto hc hw hb ht hq hg
  have hle : ∀ᶠ j in atTop, pair j f ≤ G + L * e j := by
    filter_upwards [hx] with j hj
    refine le_of_tendsto_of_tendsto (fixed_test hr' (hw j) hq hj hweak)
      (hg'.add_const (L * e j)) ?_
    filter_upwards [hx,eventually_ge_atTop j] with k hk hjk
    exact (weight_cost hc (hw j) (hw k) hq (hd k) (hpos k) hL (hb j) (hb k) hQ
      (fun x h => ha x h hjk) (herr j k hjk)).trans (add_le_add (hcomp k hk) le_rfl)
  have hlim : Tendsto (fun j => G + L * e j) atTop (𝓝 G) := by
    simpa only [mul_zero,add_zero] using (he.const_mul L).const_add G
  exact le_of_tendsto_of_tendsto (weights_tendsto hc hw hb ht hq hf) hlim hle

end MAKH.BT
