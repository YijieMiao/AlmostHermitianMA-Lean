module

public import MAKH.Envelope

@[expose] public section

open Filter Set Topology
open scoped ContDiff
namespace MAKH.Envelope

noncomputable def ramp (R : ℝ) (n : ℕ) (x : ℝ) :=
  Real.smoothTransition (x / scale R (n+2) - 1)

variable {R : ℝ} {b : ℕ → ℝ}

theorem ramp_zero (h : 0 < R) (n : ℕ) {x : ℝ} (hx : x ≤ scale R (n+2)) :
    ramp R n x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (scale_pos h _)).mpr hx))

theorem ramp_one (h : 0 < R) (n : ℕ) {x : ℝ} (hx : scale R (n+1) ≤ x) :
    ramp R n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (scale_pos h _), scale_succ R (n+1)]
  linarith

theorem ramp_smooth (R : ℝ) (n : ℕ) : ContDiff ℝ ∞ (ramp R n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

theorem ramp_deriv_zero (h : 0 < R) (n : ℕ) {x : ℝ}
    (hx : x < scale R (n+2) ∨ scale R (n+1) < x) : deriv (ramp R n) x = 0 := by
  rcases hx with hl|hr
  · have he : ramp R n =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hl] with y hy using ramp_zero h n hy.le
    rw [he.deriv_eq, deriv_const]
  · have he : ramp R n =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hr] with y hy using ramp_one h n hy.le
    rw [he.deriv_eq, deriv_const]

theorem ramp_bound (h : 0 < R) : ∃ C : ℝ, ∀ n x, ‖x * deriv (ramp R n) x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  refine ⟨2 * D,fun n x => ?_⟩
  by_cases hx : x < scale R (n+2) ∨ scale R (n+1) < x
  · rw [ramp_deriv_zero h n hx, mul_zero, norm_zero]
    positivity
  push Not at hx
  have hp := scale_pos h (n+2)
  have h1 := (one_le_div hp).mpr hx.1
  have h2 : x / scale R (n+2) ≤ 2 := by
    rw [div_le_iff₀ hp, scale_succ R (n+1)]
    linarith [hx.2]
  have ht := ((hs.differentiable (by simp) (x / scale R (n+2) - 1)).hasDerivAt).comp x
    (((hasDerivAt_id' x).div_const (scale R (n+2))).sub_const 1)
  change HasDerivAt (ramp R n)
    (deriv Real.smoothTransition (x / scale R (n+2) - 1) * (1 / scale R (n+2))) x at ht
  rw [ht.deriv, show ∀ a : ℝ, x * (a * (1 / scale R (n+2))) = x / scale R (n+2) * a from
    fun a => by ring, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ x / scale R (n+2))]
  exact mul_le_mul h2 (hD _ ⟨by linarith, by linarith⟩) (norm_nonneg _) (by norm_num)

noncomputable def weight (b : ℕ → ℝ) (n : ℕ) := b n - b (n+1)
noncomputable def smooth (R : ℝ) (b : ℕ → ℝ) (x : ℝ) :=
  ∑' n, weight b n * ramp R n x

theorem weight_nn (hm : Antitone b) (n : ℕ) : 0 ≤ weight b n :=
  sub_nonneg.mpr (hm (Nat.le_succ n))

theorem weight_sum (hb : Summable b) : Summable (weight b) :=
  hb.sub ((summable_nat_add_iff 1).mpr hb)

theorem weight_tail (hb : Summable b) (n : ℕ) : ∑' i, weight b (i+n) = b n := by
  have ht := (summable_nat_add_iff n).mpr hb
  have hu := (summable_nat_add_iff 1).mpr ht
  simp only [weight, show ∀ i, i+n+1 = i+1+n from fun i => by omega]
  rw [ht.tsum_sub hu, ht.tsum_eq_zero_add]
  simp

theorem smooth_sum (hm : Antitone b) (hb : Summable b) (R x : ℝ) :
    Summable (fun n => weight b n * ramp R n x) :=
  (weight_sum hb).of_nonneg_of_le
    (fun _ => mul_nonneg (weight_nn hm _) (Real.smoothTransition.nonneg _))
    (fun _ => mul_le_of_le_one_right (weight_nn hm _) (Real.smoothTransition.le_one _))

theorem smooth_nn (hm : Antitone b) (R x : ℝ) : 0 ≤ smooth R b x :=
  tsum_nonneg fun _ => mul_nonneg (weight_nn hm _) (Real.smoothTransition.nonneg _)

theorem smooth_mono (h : 0 < R) (hm : Antitone b) (hb : Summable b) :
    Monotone (smooth R b) := by
  intro x y hxy
  exact (smooth_sum hm hb R x).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (sub_le_sub_left_or_right hxy n)) (weight_nn hm _))
      (smooth_sum hm hb R y)
where
  sub_le_sub_left_or_right {x y : ℝ} (hxy : x ≤ y) (n : ℕ) :
      x / scale R (n+2) - 1 ≤ y / scale R (n+2) - 1 :=
    by linarith [div_le_div_of_nonneg_right hxy (scale_pos h (n+2)).le]

theorem smooth_prefix (h : 0 < R) (hm : Antitone b) (hb : Summable b) (n : ℕ)
    {x : ℝ} (hx : scale R (n+1) ≤ x) :
    smooth R b x = (∑ i ∈ Finset.range n, weight b i * ramp R i x) + b n := by
  unfold smooth
  rw [← (smooth_sum hm hb R x).sum_add_tsum_nat_add n]
  congr 1
  convert weight_tail hb n using 1
  apply tsum_congr
  intro i
  rw [ramp_one h _ ((scale_anti h (show n+1 ≤ i+n+1 by omega)).trans hx),mul_one]

theorem smooth_at_scale (h : 0 < R) (hm : Antitone b) (hb : Summable b) (n : ℕ) :
    smooth R b (scale R (n+1)) = b n := by
  rw [smooth_prefix h hm hb n le_rfl, Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [ramp_zero h i (scale_anti h (by omega)), mul_zero]

theorem smooth_pos (h : 0 < R) (hp : ∀ n, 0 < b n) (hm : Antitone b) (hb : Summable b)
    {x : ℝ} (hx : 0 < x) : 0 < smooth R b x := by
  obtain ⟨n,hn⟩ := ((scale_zero (R := R)).eventually (gt_mem_nhds hx)).exists
  exact (hp n).trans_le ((smooth_at_scale h hm hb n).symm.le.trans
    (smooth_mono h hm hb ((scale_anti h (Nat.le_succ n)).trans hn.le)))

theorem local_prefix (h : 0 < R) (hm : Antitone b) (hb : Summable b) {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, scale R (n+1) < x ∧ smooth R b =ᶠ[𝓝 x]
      fun y => (∑ i ∈ Finset.range n, weight b i * ramp R i y) + b n := by
  obtain ⟨n, hn⟩ := ((scale_zero (R := R)).eventually (gt_mem_nhds hx)).exists
  have hl := (scale_anti h (Nat.le_succ n)).trans_lt hn
  refine ⟨n, hl, ?_⟩
  filter_upwards [lt_mem_nhds hl] with y hy using smooth_prefix h hm hb n hy.le

theorem smooth_regular (h : 0 < R) (hm : Antitone b) (hb : Summable b) :
    ContDiffOn ℝ ∞ (smooth R b) (Ioi 0) := by
  intro x hx
  obtain ⟨n, _, he⟩ := local_prefix h hm hb hx
  apply ContDiffAt.contDiffWithinAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact (ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (ramp_smooth R i).contDiffAt).add contDiffAt_const

theorem smooth_deriv_series (h : 0 < R) (hm : Antitone b) (hb : Summable b)
    {x : ℝ} (hx : 0 < x) :
    x * deriv (smooth R b) x = ∑' i, weight b i * (x * deriv (ramp R i) x) := by
  obtain ⟨n, hn, he⟩ := local_prefix h hm hb hx
  have hd := (HasDerivAt.fun_sum (u := Finset.range n) (A := fun i y => weight b i * ramp R i y)
    (A' := fun i => weight b i * deriv (ramp R i) x)
    (fun i _ => (((ramp_smooth R i).differentiable (by simp) x).hasDerivAt).const_mul
      (weight b i))).add_const (b n)
  rw [he.deriv_eq, hd.deriv, Finset.mul_sum, tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i hi
    rw [Finset.mem_range] at hi
    have hl : scale R (i+1) < x := (scale_anti h (by omega : n+1 ≤ i+1)).trans_lt hn
    rw [ramp_deriv_zero h i (.inr hl), mul_zero, mul_zero]

theorem smooth_deriv_limit (h : 0 < R) (hm : Antitone b) (hb : Summable b) :
    Tendsto (fun x => x * deriv (smooth R b) x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := ramp_bound h
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun x i => weight b i * (x * deriv (ramp R i) x)) (g := fun _ => (0:ℝ))
    (𝓕 := 𝓝[>] (0:ℝ)) ((weight_sum hb).mul_right C) (fun i => by
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (scale_pos h (i+2)))] with x hx
      rw [ramp_deriv_zero h i (.inl hx), mul_zero, mul_zero])
    (Eventually.of_forall fun x i => by
      rw [norm_mul, Real.norm_of_nonneg (weight_nn hm _)]
      exact mul_le_mul_of_nonneg_left (hC i x) (weight_nn hm _))
  rw [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (smooth_deriv_series h hm hb hx).symm

end MAKH.Envelope
