module

public import MAKH.BTMaxPSH
public import Mathlib.Topology.NhdsSet


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem SmoothPSH.congr (J : E →L[ℝ] E) (K : Set E) {u v : E → ℝ}
    (h : SmoothPSH J v K) {x : E} (hx : x ∈ K) (hu : u =ᶠ[𝓝 x] v) :
    ContDiffAt ℝ ∞ u x ∧ ∀ X, 0 ≤ Jet.d2 u x X X + Jet.d2 u x (J X) (J X) := by
  refine ⟨(h x hx).1.congr_of_eventuallyEq hu,fun X => ?_⟩
  unfold Jet.d2
  rw [(hu.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)]
  exact (h x hx).2 X

/-- A single collar and a single inner ball for the entire decreasing
sequence. No bounds or smoothness outside the closed ball are needed. -/
theorem glue_sequence {R B : ℝ} {z : E} {v : ℕ → E → ℝ} {J : E →L[ℝ] E}
    (hR : 0 < R) (hs : ∀ j, SmoothPSH J (v j) (closedBall z R))
    (ha : ∀ y ∈ closedBall z R, Antitone (fun j => v j y))
    (hb : ∀ j, ∀ y ∈ closedBall z R, |v j y| ≤ B) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ (w : ℕ → E → ℝ) (C : ℝ),
      (∀ j, SmoothPSH J (w j) (closedBall z R)) ∧
      (∀ y ∈ closedBall z R, Antitone (fun j => w j y)) ∧
      (∀ j, ∀ y ∈ closedBall z R, |w j y| ≤ C) ∧
      (∀ᶠ y in 𝓝ˢ (sphere z R), ∀ j k, w j y = w k y) ∧
      ∀ᶠ y in 𝓝ˢ (closedBall z r), ∀ j, w j y = v j y := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 z (mem_closedBall_self hR.le))
  let a := 6 * (B+1)/R^2
  have hap : 0 ≤ a := by unfold a; positivity
  have har : a * R^2 = 6 * (B+1) := div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
  let β := fun y : E => a * ‖y-z‖^2 - 3 * (B+1)
  have hβ : SmoothPSH J β (closedBall z R) :=
    SmoothPSH.barrier J _ z a _ hap
  let w := fun j y => if y ∈ closedBall z R then softMax (v j y) (β y) else β y
  have hw (j) (y) (hy : y ∈ closedBall z R) : w j y = softMax (v j y) (β y) :=
    ite_eq_left hy
  have hc (x : E) (hx : x ∈ sphere z R) :
      ∀ᶠ y in 𝓝 x, ∀ j, w j y = β y := by
    have hr : ‖x-z‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hx
    have h₁ : B + 1 < β x := by dsimp [β]; rw [hr,har]; linarith
    have h₂ : Continuous β := by unfold β; fun_prop
    filter_upwards [h₂.continuousAt.eventually (lt_mem_nhds h₁)] with y hy
    intro j
    by_cases hm : y ∈ closedBall z R
    · rw [hw j y hm]
      exact softMax_right (le_trans (add_le_add_left (abs_le.mp (hb j y hm)).2 1)
        (le_of_lt hy))
    exact ite_eq_right hm
  refine ⟨R/4,by positivity,by linarith,w,3*(B+1)+1,?_,?_,?_,?_,?_⟩
  · intro j y hy
    rcases (mem_closedBall.mp hy).lt_or_eq with hi|he
    · refine SmoothPSH.congr J _ ((hs j).softMax hβ) hy ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hi)] with t ht
      exact hw j t (ball_subset_closedBall ht)
    exact SmoothPSH.congr J _ hβ hy ((hc y (mem_sphere.mpr he)).mono fun _ hh => hh j)
  · intro y hy i j hij
    exact (hw j y hy).le.trans ((softMax_mono (ha y hy hij) le_rfl).trans (hw i y hy).ge)
  · intro j y hy
    have hl := abs_le.mp (hb j y hy)
    have hy' : ‖y-z‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hup : β y ≤ 3 * (B+1) := by
      dsimp [β]
      linarith only [har,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) hap]
    rw [hw j y hy,abs_le]
    have h := softMax_bounds (v j y) (β y)
    refine ⟨(le_trans (by linarith : -(3*(B+1)+1) ≤ v j y) (le_max_left _ _)).trans h.1,
      h.2.trans (by gcongr;exact max_le (by linarith) hup)⟩
  · apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    filter_upwards [hc x hx] with y hy j k
    exact (hy j).trans (hy k).symm
  · apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    have hi : x ∈ ball z (R/2) := mem_ball.mpr (lt_of_le_of_lt
      (mem_closedBall.mp hx) (by linarith))
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy j
    have hy' : ‖y-z‖ ≤ R/2 := by simpa only [dist_eq_norm] using (mem_ball.mp hy).le
    have hm : y ∈ closedBall z R := mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith))
    rw [hw j y hm]
    apply softMax_left
    dsimp [β]
    linarith only [hB,har,(abs_le.mp (hb j y hm)).1,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) hap]

end MAKH.BT
