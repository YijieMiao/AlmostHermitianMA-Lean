module

public import MAKH.CTWContinueFinal

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [CompleteSpace X]
  [NormedAddCommGroup Y]

/-- The iterates lie in the chosen class. Only the limit needs the
ambient complete space. The invariant bounds the total remaining step
length by twice the current residual times the inverse estimate. -/
theorem iterate_residual (P : X → Prop) (hp : P 0)
    (A : X → Y) (h0 : A 0 = 0) (y : Y) {K r : ℝ} (hK : 0 < K)
    (hs : 2*K*‖y‖ ≤ r) (hc : ContinuousOn A (closedBall 0 r))
    (hstep : ∀ x, P x → ‖x‖ + 2*K*‖A x - y‖ ≤ r → ∃ z, P z ∧
      ‖z - x‖ ≤ K * ‖A x - y‖ ∧ ‖A z - y‖ ≤ ‖A x - y‖ / 2) :
    ∃ x ∈ closedBall (0 : X) r, A x = y := by
  let B : Set X := {x | P x ∧ ‖x‖ + 2*K*‖A x - y‖ ≤ r}
  have hb : (0 : X) ∈ B := ⟨hp, by simpa only [norm_zero,zero_add,h0,zero_sub,norm_neg] using hs⟩
  have he (x : B) : ∃ z : B, ‖(z : X) - x‖ ≤ K * ‖A x - y‖ ∧
      ‖A z - y‖ ≤ ‖A x - y‖ / 2 := by
    obtain ⟨z,hz,hd,hr⟩ := hstep x x.property.1 x.property.2
    have hn : ‖z‖ ≤ ‖z - x‖ + ‖(x:X)‖ := by simpa using norm_add_le (z - x) (x:X)
    have h : ‖z‖ + 2*K*‖A z - y‖ ≤ r := by
      linarith only [hn,hd,x.property.2,mul_le_mul_of_nonneg_left hr hK.le]
    exact ⟨⟨z,hz,h⟩,hd,hr⟩
  choose F hD hR using he
  let v : ℕ → B := Nat.rec ⟨0,hb⟩ (fun _ b ↦ F b)
  let u : ℕ → X := fun n ↦ (v n).val
  have hres (n : ℕ) : ‖A (u n) - y‖ ≤ ‖y‖ * (1/2:ℝ)^n := by
    induction n with
    | zero =>
      change ‖A 0 - y‖ ≤ _
      simp [h0]
    | succ n ih =>
      refine (hR (v n)).trans ?_
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right ih (by norm_num)
  have hseq : CauchySeq u := by
    refine cauchySeq_of_le_geometric (1/2) (K * ‖y‖) (by norm_num) fun n ↦ ?_
    rw [dist_comm,dist_eq_norm,mul_assoc]
    exact (hD (v n)).trans (mul_le_mul_of_nonneg_left (hres n) hK.le)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hseq
  have hu : ∀ᶠ n in atTop, u n ∈ closedBall (0:X) r := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_right (by positivity)).trans (v n).property.2
  have hm := isClosed_closedBall.mem_of_tendsto hx hu
  have ht := (hc x hm).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,hu⟩)
  have hy : Tendsto (fun n ↦ A (u n) - y) atTop (𝓝 0) :=
    squeeze_zero_norm hres (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).const_mul ‖y‖)
  exact ⟨x,hm,sub_eq_zero.mp (tendsto_nhds_unique (ht.sub_const y) hy)⟩

end MAKH.CTW
