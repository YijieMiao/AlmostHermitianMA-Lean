module

public import MAKH.BTLineRegularize
public import MAKH.BTSharedBarrier

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 520000

/-- Extract an actually decreasing sequence by choosing the next smoothing
scale using the preceding smooth majorant. No monotonicity of the kernel
as a function of scale is needed. -/
theorem decreasing_of_regularize (hu : UpperSemicontinuous u) (hrR : r < R)
    (h : ∀ δ : ℝ, 0 < δ →
      ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ SmoothPSH J f (closedBall z r) ∧
        (∀ x ∈ closedBall z R, u x ≤ f x) ∧
        ∀ x : E, ∀ c : ℝ, (∀ y ∈ ball x δ, u y ≤ c) → f x ≤ c) :
    DecreasingPSH J z r u := by
  choose! f hf hpsh hmaj hup using h
  obtain ⟨ε,hε,h₀,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hs (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ d : ℝ, 0 < d ∧ d ≤ ε (n+1) ∧
      ∀ x ∈ closedBall z r, f d x + ε (n+1) ≤ f δ x + ε n := by
    obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall z R).uniformContinuousOn_of_continuous
        (hf δ hδ).continuous.continuousOn) (ε n - ε (n+1))
      (sub_pos.mpr (hε (Nat.lt_succ_self n)))
    let d := min (ε (n+1)) (min b (R-r))
    have hd : 0 < d := lt_min (h₀ _) (lt_min hb (sub_pos.mpr hrR))
    refine ⟨d,hd,min_le_left _ _,fun x hx => ?_⟩
    have hh : f d x ≤ f δ x + (ε n - ε (n+1)) := by
      apply hup d hd
      intro y hy
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp hy)).2
      have hy' : y ∈ closedBall z R :=
        mem_closedBall.mpr ((dist_triangle y x z).trans (by linarith [mem_closedBall.mp hx]))
      have hx' := closedBall_subset_closedBall hrR.le hx
      have he := hb' y hy' x hx' h₁
      rw [Real.dist_eq] at he
      exact (hmaj δ hδ y hy').trans (by linarith [(abs_lt.mp he).2])
    linarith
  choose! d hd hdε hanti using hs
  let δ : ℕ → ℝ := Nat.rec (ε 0) d
  have hd' (n : ℕ) : 0 < δ n ∧ δ n ≤ ε n := by
    induction n with
    | zero => exact ⟨h₀ 0,le_rfl⟩
    | succ n ih => exact ⟨hd n (δ n) ih.1,hdε n (δ n) ih.1⟩
  have hm := closedBall_subset_closedBall (x:=z) hrR.le
  refine ⟨fun n x => f (δ n) x + ε n,fun n =>
    (hpsh _ (hd' n).1).add_const _,?_,?_⟩
  · exact fun x hx => antitone_nat_of_succ_le fun n => hanti n (δ n) (hd' n).1 x hx
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro a ha
    obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp
      ((upperSemicontinuousAt_iff.mp (hu x)) (u x + a/2) (by linarith))
    filter_upwards [ht.eventually (gt_mem_nhds (lt_min hb (half_pos ha)))] with n hn
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
    have h₃ := hup (δ n) (hd' n).1 x (u x + a/2)
      (fun y hy => (hb' (((mem_ball.mp hy).trans_le (hd' n).2).trans h₁)).le)
    have h₄ := hmaj (δ n) (hd' n).1 x (hm hx)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h₀ n]

end MAKH.BT
