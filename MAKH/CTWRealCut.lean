module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealGraph

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

omit [CompactSpace M] in
theorem of_modulus {f : M → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, |f x - f y| ≤ C * dist x y ^ (α:ℝ)) : MemHolder α f := by
  let K : ℝ≥0 := ⟨C,hc⟩
  refine ⟨K, fun x y => ?_⟩
  rw [edist_nndist,edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, ← dist_nndist, ← dist_nndist, Real.dist_eq]
  exact h x y

theorem cut_mem {p : M} {r : ℝ} (hr : 0 < r) (ha' : α ≤ 1)
    {f : M → ℝ} {C : ℝ≥0} (h : HolderOnWith C α f (ball p (2*r))) :
    MemHolder α (fun q => min (max (2*r-dist q p) 0) r * f q) := by
  let g (q : M) := min (max (2*r-dist q p) 0) r
  have hl : LipschitzWith 1 g := by
    have h₁ : LipschitzWith 1 (fun q => 2*r-dist q p) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_sub_left]
      exact (LipschitzWith.dist_left p).dist_le_mul x y
    exact (h₁.max_const 0).min_const r
  obtain ⟨K,hK⟩ := (holderWith_one.mpr hl).memHolder.of_le ha'
  have hd (q : M) (hq : q ∉ ball p (2*r)) : g q = 0 := by
    have he : 2*r ≤ dist q p := not_lt.mp hq
    simp [g, max_eq_right (sub_nonpos.mpr he),hr.le]
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ ball p (2*r), |f q| ≤ B := by
    refine ⟨C * (2*r) ^ (α:ℝ) + |f p|,by positivity,fun q hq => ?_⟩
    have hq' := h.dist_le_of_le hq (mem_ball_self (by positivity)) (mem_ball.mp hq).le
    rw [Real.dist_eq] at hq'
    exact (by simpa using (abs_add_le (f q-f p) (f p)) : |f q| ≤ _).trans (add_le_add hq' le_rfl)
  obtain ⟨B,hB,hb⟩ := hB
  have step (x y : M) (hy : y ∈ ball p (2*r)) :
      |g x * f x - g y * f y| ≤ (r*C+K*B) * dist x y ^ (α:ℝ) := by
    have h₁ : |g x * (f x-f y)| ≤ r * C * dist x y ^ (α:ℝ) := by
      by_cases hx : x ∈ ball p (2*r)
      · have hg : |g x| ≤ r := (abs_of_nonneg (le_min (le_max_right _ _) hr.le)).le.trans
          (min_le_right _ _)
        rw [abs_mul,mul_assoc]
        exact mul_le_mul hg (by simpa [Real.dist_eq] using h.dist_le hx hy)
          (abs_nonneg _) hr.le
      rw [hd x hx,zero_mul,abs_zero]
      positivity
    have h₂ : |(g x-g y)*f y| ≤ K * B * dist x y ^ (α:ℝ) := by
      rw [abs_mul,mul_right_comm (K:ℝ)]
      exact mul_le_mul (by simpa [Real.dist_eq] using hK.dist_le x y) (hb y hy)
        (abs_nonneg _) (by positivity)
    rw [show g x*f x-g y*f y = g x*(f x-f y)+(g x-g y)*f y by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  refine of_modulus (C := r*C+K*B) (by positivity) ?_
  intro x y
  change |g x * f x - g y * f y| ≤ _
  by_cases hy : y ∈ ball p (2*r)
  · exact step x y hy
  by_cases hx : x ∈ ball p (2*r)
  · rw [abs_sub_comm,dist_comm]
    exact step y x hx
  rw [hd x hx,hd y hy,zero_mul,zero_mul,sub_zero,abs_zero]
  positivity

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem localized (ha : 0 < α) (ha' : α ≤ 1) {s : Set M} (f : X → M → ℝ)
    (hp : ∀ x, ∃ C, HolderOnWith C α (f x) s)
    (h : ∀ q ∈ s, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x q)
    {p : M} {r : ℝ} (hr : 0 < r) (hs : ball p (2*r) ⊆ s) :
    ∃ L : X →L[ℝ] (space M α), ∀ x q, q ∈ ball p r → ev M α (L x) q = f x q := by
  let g (q : M) := min (max (2*r-dist q p) 0) r
  have hm (x : X) : MemHolder α (fun q => g q * f x q) := by
    obtain ⟨C,hC⟩ := hp x
    exact cut_mem hr ha' (hC.mono hs)
  have ht (q : M) : ∃ T : X →L[ℝ] ℝ, ∀ x, T x = g q * f x q := by
    by_cases hq : q ∈ ball p (2*r)
    · obtain ⟨T,hT⟩ := h q (hs hq)
      exact ⟨g q • T,fun x => by simp [hT]⟩
    have he : 2*r ≤ dist q p := not_lt.mp hq
    exact ⟨0,fun x => by simp [g,max_eq_right (sub_nonpos.mpr he),hr.le]⟩
  obtain ⟨L,hL⟩ := bounded_lift _ (fun x => (hm x).holderWith.continuous ha) hm ht
  refine ⟨r⁻¹ • L,fun x q hq => ?_⟩
  have he : g q = r := min_eq_right ((by linarith [mem_ball.mp hq] : r ≤ 2*r-dist q p).trans
    (le_max_left _ _))
  rw [smul_apply,map_smul,ContinuousMap.smul_apply,hL,he,smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

end MAKH.CTW.HSpace
