module

public import MAKH.ViscUpperIntegral
public import MAKH.ViscUpperTilt
public import MAKH.BTEssential

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

set_option maxHeartbeats 1800000

open scoped Matrix.Norms.L2Operator

/-- A strict inequality at an upper contact persists after a small
quadratic tilt. Lower the tilted polynomial at the centre by half of
the boundary gain. This would force a crossing ruled out by weighted
comparison and the essential upper representative property. -/
theorem upper_contact_of_comparison (h : Approx J v z R u f)
    (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R)
    (hq : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X : E, 0 ≤ Jet.d2 q y X X + Jet.d2 q y (J X) (J X))
    (hm : IsLocalMax (u-q) z)
    (hcomp : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ s : ℝ, 0 < s → s < r₀ →
      ∀ w : E → ℝ, SmoothPSH J w (closedBall z s) →
        (∀ y ∈ sphere z s, u y < w y) →
        (∫ y in closedBall z s, (max (u y-w y) 0)^2 * f y) ≤
          ∫ y in closedBall z s, (max (u y-w y) 0)^2 * density J v w y) :
    f z ≤ density J v q z := by
  by_contra! hlt
  obtain ⟨r₀,hr₀,hr₁,compare⟩ := hcomp
  obtain ⟨t,ht,hgap⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((density_tilted_limit J v z (hq.self_of_nhds.of_le (by simp))).eventually
      (gt_mem_nhds hlt))).exists
  have hcont (c : ℝ) (s : Set E) (hs : ∀ y ∈ s, ContDiffAt ℝ ∞ q y) :
      ContinuousOn (density J v (tilted q z t c)) s :=
    (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn
      (matrix_continuousOn J v fun y hy ↦ (smooth_tilted z t c (hs y hy)).of_le (by simp))
  have hdc : ContinuousAt (density J v (tilted q z t 0)) z :=
    (hcont 0 {y | ContDiffAt ℝ ∞ q y} (fun _ hy ↦ hy)).continuousAt hq
  have hnear : ∀ᶠ y in 𝓝 z, density J v (tilted q z t 0) y < f y :=
    hdc.eventually_lt (hf.continuousAt (closedBall_mem_nhds z hR)) hgap
  have hm' : ∀ᶠ y in 𝓝 z, u y-q y ≤ u z-q z := hm
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hq.and (hs.and (hm'.and hnear)))
  let s := min δ (r₀/2)
  have hsp : 0 < s := lt_min hδ (half_pos hr₀)
  have hsr : s < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hsmall := (closedBall_subset_closedBall (show s ≤ δ from min_le_left _ _)).trans hball
  let c := u z - q z - t*s^2/2
  let w := tilted q z t c
  have hpsh : SmoothPSH J w (closedBall z s) :=
    psh_tilted z c ht.le (fun y hy ↦ ⟨(hsmall hy).1,(hsmall hy).2.1⟩)
  have hpos : 0 < t*s^2 := by positivity
  have hboundary (y) (hy : y ∈ sphere z s) : u y < w y := by
    have h := (hsmall (sphere_subset_closedBall hy)).2.2.1
    unfold w
    rw [tilted_apply,mem_sphere.mp hy]
    unfold c
    linarith only [h,hpos]
  have hgap' (y) (hy : y ∈ closedBall z s) : density J v w y < f y := by
    have hd : ContDiffAt ℝ 2 q y := (hsmall hy).1.of_le (by simp)
    have he : density J v w y = density J v (tilted q z t 0) y := by
      unfold w density
      rw [matrix_tilted J v z t c hd,matrix_tilted J v z t 0 hd]
    exact he.trans_lt (hsmall hy).2.2.2
  have hw := h.no_crossing hsp (hsr.trans hr₁)
    (fun _ ha _ hs₁ hs₂ ↦ h.essential ha hs₁ hs₂)
    (fun y hy ↦ (hpsh y hy).1.continuousAt.continuousWithinAt)
    (hf.mono (closedBall_subset_closedBall (hsr.trans hr₁).le))
    (hcont c _ (fun _ hy ↦ (hsmall hy).1)) hgap'
    (compare s hsp hsr w hpsh hboundary)
  change u z ≤ tilted q z t c z at hw
  rw [tilted_apply,dist_self] at hw
  unfold c at hw
  linarith only [hw,hpos]

end MAKH.BT

