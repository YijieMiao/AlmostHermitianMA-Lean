module

public import MAKH.BTPass
public import MAKH.BTEnergy
public import MAKH.BTDensityPSH
public import MAKH.BTSmoothMax

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_local {x : E} (h : u =ᶠ[𝓝 x] q) :
    density J v u x = density J v q x := by
  have he : Chart.dc (fun _ => J) u =ᶠ[𝓝 x] Chart.dc (fun _ => J) q := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    simp only [Chart.dc,hy]
  simp only [density,matrix,Chart.complexHessian,Chart.type11,Chart.ddc,he.fderiv_eq]

/-- An agreement collar at the outer boundary is created by a regularized
maximum. The actual approximation remains unchanged on the smaller ball. -/
theorem interior_cost (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (hR : 0 < R)
    {w : ℕ → E → ℝ} {B : ℝ}
    (hw : ∀ j, SmoothPSH J (w j) (closedBall z R))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => w j x))
    (hb : ∀ j, ∀ x ∈ closedBall z R, |w j x| ≤ B)
    (hm : ∀ {a b : E → ℝ}, SmoothPSH J a (closedBall z R) →
      SmoothPSH J b (closedBall z R) → (∀ x ∈ closedBall z R, b x ≤ a x) →
      (∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) →
      (∫ x in closedBall z R, density J v a x) = (∫ x in closedBall z R, density J v b x) ∧
      (∫ x in closedBall z R, (a x - b x) * density J v b x) ≤
        (∫ x in closedBall z R, a x * density J v a x) -
        (∫ x in closedBall z R, b x * density J v b x)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ r : ℝ, r < r₀ → ∀ j k, j ≤ k →
        (∫ x in closedBall z r, (w j x - w k x) * density J v (w k) x) ≤ e j := by
  obtain ⟨r₀,hr₀,hr₀',a,C,hp,ht,hu,hb',hi⟩ := glue_sequence hR hw ha hb
  have hc (j : ℕ) : ContinuousOn (a j) (closedBall z R) :=
    fun y hy => (hp j y hy).1.continuousAt.continuousWithinAt
  obtain ⟨e,he,hc'⟩ := energy_cost (isCompact_closedBall z R) hc
    (fun k => (hp k).continuousOn v) (fun k => (hp k).nonneg hJ v) ht hu
    (fun j k hjk => hm (hp j) (hp k) (fun x hx => ht x hx hjk)
      (hb'.mono fun _ h => h j k))
  refine ⟨r₀,hr₀,hr₀',e,he,?_⟩
  intro r hr j k hjk
  refine le_trans (le_of_eq ?_) (hc' j k hjk _ (closedBall_subset_closedBall
    (hr.trans hr₀').le) measurableSet_closedBall)
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  have h (i : ℕ) : a i =ᶠ[𝓝 x] w i := (hi.filter_mono
    (nhds_le_nhdsSet (closedBall_subset_closedBall hr.le hx))).mono fun _ h' => h' i
  dsimp only
  rw [density_local (J := J) (v := v) (h k), (h k).eq_of_nhds, (h j).eq_of_nhds]

/-- Reduction of the weak subsolution inequality to the two local
smooth calculations. Only compactly supported fixed tests enter Approx. -/
theorem comparison_from_smooth (hJ : ∀ X, J (J X) = -X)
    (hs : Approx J v z R u f) (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R)
    (hm : ∀ {a b : E → ℝ}, SmoothPSH J a (closedBall z R) →
      SmoothPSH J b (closedBall z R) → (∀ x ∈ closedBall z R, b x ≤ a x) →
      (∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) →
      (∫ x in closedBall z R, density J v a x) = (∫ x in closedBall z R, density J v b x) ∧
      (∫ x in closedBall z R, (a x - b x) * density J v b x) ≤
        (∫ x in closedBall z R, a x * density J v a x) -
        (∫ x in closedBall z R, b x * density J v b x))
    (hc : ∀ {r : ℝ} {a b : E → ℝ}, 0 < r → SmoothPSH J a (closedBall z r) →
      SmoothPSH J b (closedBall z r) → (∀ x ∈ sphere z r, a x < b x) →
      (∫ x in closedBall z r, (max (a x - b x) 0)^2 * density J v a x) ≤
        (∫ x in closedBall z r, (max (a x - b x) 0)^2 * density J v b x)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ q : E → ℝ, SmoothPSH J q (closedBall z r) → (∀ x ∈ sphere z r, u x < q x) →
      (∫ x in closedBall z r, (max (u x - q x) 0)^2 * f x) ≤
        ∫ x in closedBall z r, (max (u x - q x) 0)^2 * density J v q x := by
  obtain ⟨w,B,hw,ha,hb,ht,hweak⟩ := hs
  obtain ⟨r₀,hr₀,hr₀',e,he,herr⟩ := interior_cost hJ v hR hw ha hb hm
  refine ⟨r₀,hr₀,hr₀',?_⟩
  intro r hr hr' q hq hlt
  have hh := hr'.trans hr₀'
  have hsub : closedBall z r ⊆ closedBall z R := closedBall_subset_closedBall hh.le
  have hw' (j : ℕ) : SmoothPSH J (w j) (closedBall z r) := fun x hx => hw j x (hsub hx)
  exact pass_comparison (w := w) (d := fun j => density J v (w j)) hr hh
    (fun j x hx => (hw' j x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => ha x (hsub hx)) (fun j x hx => hb j x (hsub hx))
    (fun x hx => ht x (hsub hx)) (fun j => (hw' j).continuousOn v)
    (fun j => (hw' j).nonneg hJ v) hweak (hf.mono hsub)
    (fun x hx => (hq x hx).1.continuousAt.continuousWithinAt)
    (hq.continuousOn v) hlt (fun j => hc hr (hw' j) hq) he (herr r hr')

end MAKH.BT
