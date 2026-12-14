module

public import MAKH.BTSharedIntegral


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
variable {n : ℕ}

/-- Adding a constant preserves plurisubharmonicity pointwise. -/
theorem SmoothPSH.add_const {J : E →L[ℝ] E} {K : Set E} {f : E → ℝ}
    (h : SmoothPSH J f K) (c : ℝ) : SmoothPSH J (fun y => f y + c) K := by
  have hD : fderiv ℝ (fun y => f y+c) = fderiv ℝ f := funext fun _ => fderiv_add_const c
  intro y hy
  refine ⟨(h y hy).1.add contDiffAt_const,fun X => ?_⟩
  unfold Jet.d2
  rw [hD]
  exact (h y hy).2 X

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Given an arbitrary smaller ball, one barrier works for both decreasing
sequences and all small upward shifts. No exterior bound is used. -/
theorem shared_barrier (J : E →L[ℝ] E) (v : Fin n → E) (z : E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {B : ℝ} (hB : 0 ≤ B) :
    ∃ β : E → ℝ, SmoothPSH J β (closedBall z R) ∧ ∀ f : E → ℝ,
      SmoothPSH J f (closedBall z R) → (∀ x ∈ closedBall z R, |f x| ≤ B) →
      (∀ ε ∈ Icc (0 : ℝ) 1,
        SmoothPSH J (fun x => softMax (f x+ε) (β x)) (closedBall z R) ∧
        (∀ᶠ x in 𝓝ˢ (sphere z R), softMax (f x+ε) (β x) = β x) ∧
        ∀ᶠ x in 𝓝ˢ (closedBall z r), softMax (f x+ε) (β x) = f x+ε) ∧
      ∀ φ : E → ℝ, ContinuousOn φ (closedBall z R) →
        Tendsto (fun ε => ∫ x in closedBall z R,
          φ x * density J v (fun y => softMax (f y+ε) (β y)) x) (𝓝 0)
          (𝓝 (∫ x in closedBall z R,
            φ x * density J v (fun y => softMax (f y+0) (β y)) x)) := by
  have hR : 0 < R := hr.trans hrR
  have hrr : 0 < R^2-r^2 := by nlinarith
  let a := (2*B+6)/(R^2-r^2)
  let b := a*r^2+B+3
  let β := fun x : E => a * ‖x-z‖^2 - b
  have ha : 0 ≤ a := by unfold a; positivity
  have har : a * (R^2-r^2) = 2*B+6 := div_mul_cancel₀ _ hrr.ne'
  have hβ : SmoothPSH J β (closedBall z R) := SmoothPSH.barrier J _ z a b ha
  refine ⟨β,hβ,fun f hf hb => ⟨?_,?_⟩⟩
  · intro ε hε
    refine ⟨(hf.add_const ε).softMax hβ,?_,?_⟩
    · apply mem_nhdsSet_iff_forall.mpr
      intro x hx
      have hx' := sphere_subset_closedBall hx
      have he : ‖x-z‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hx
      have hl : f x + ε + 1 < β x := by
        dsimp [β,b]
        rw [he]
        linarith only [har,(abs_le.mp (hb x hx')).2,hε.2]
      have hc : ContinuousAt (fun y => f y + ε + 1) x :=
        ((hf x hx').1.continuousAt.add continuousAt_const).add continuousAt_const
      filter_upwards [hc.eventually_lt (hβ x hx').1.continuousAt hl] with y hy
      exact softMax_right hy.le
    · apply mem_nhdsSet_iff_forall.mpr
      intro x hx
      have hx' := closedBall_subset_closedBall hrR.le hx
      have he : ‖x-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hx
      have hl : β x + 1 < f x + ε := by
        dsimp [β,b]
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) ha,
          (abs_le.mp (hb x hx')).1,hε.1]
      have hc : ContinuousAt (fun y => f y + ε) x := (hf x hx').1.continuousAt.add continuousAt_const
      have hc' : ContinuousAt (fun y => β y + 1) x := (hβ x hx').1.continuousAt.add continuousAt_const
      filter_upwards [hc'.eventually_lt hc hl] with y hy
      exact softMax_left hy.le
  · intro φ hφ
    refine integral_density_parametric J v (F:=fun ε y => softMax (f y+ε) (β y)) ?_ hφ
    intro p hp
    have h₁ : ContDiffAt ℝ 2 (fun q : ℝ × E => f q.2 + q.1) p :=
      (((hf p.2 hp).1.of_le (by simp)).comp p contDiffAt_snd).add contDiffAt_fst
    have h₂ : ContDiffAt ℝ 2 (fun q : ℝ × E => β q.2) p :=
      ((hβ p.2 hp).1.of_le (by simp)).comp p contDiffAt_snd
    exact h₁.add ((positivePart_smooth.of_le (by simp)).contDiffAt.comp p (h₂.sub h₁))

end MAKH.BT
