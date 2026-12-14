module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Geometric summation of Dini moduli

The comparison in MA §4.1 is proved for any ratio in (0,1). The reverse estimate
in §5 is also localized to any smaller initial radius. The Dini integral is
encoded by integrability, not by an inequality on a possibly undefined integral.
-/

open Set MeasureTheory Filter

namespace MAKH

variable {ω : ℝ → ℝ} {R q : ℝ}

private theorem scale_mem (hR : 0 < R) (hq : 0 < q) (h1 : q < 1) (i : ℕ) :
    R * q ^ i ∈ Ioc 0 R :=
  ⟨mul_pos hR (pow_pos hq i),
    mul_le_of_le_one_right hR.le (pow_le_one₀ hq.le h1.le)⟩

private theorem annuli_cover (hR : 0 < R) (hq : 0 < q) (h1 : q < 1) :
    (⋃ i : ℕ, Ioc (R * q ^ (i+1)) (R * q ^ i)) = Ioc 0 R := by
  ext t
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(scale_mem hR hq h1 (i+1)).1.trans hi.1, hi.2.trans (scale_mem hR hq h1 i).2⟩
  · intro ht
    obtain ⟨i, ha, hb⟩ := exists_nat_pow_near_of_lt_one
      (div_pos ht.1 hR) ((div_le_one hR).2 ht.2) hq h1
    exact ⟨i, by rw [mul_comm]; exact (lt_div_iff₀ hR).1 ha,
      by rw [mul_comm]; exact (div_le_iff₀ hR).1 hb⟩

private theorem scales_antitone (hR : 0 < R) (hq : 0 < q) (h1 : q < 1) :
    Antitone (fun i : ℕ => R * q ^ i) := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (scale_mem hR hq h1 i).1.le h1.le

private theorem integrable_dini_away {a b : ℝ} (ha : 0 < a) (hb : b ≤ R)
    (hm : MonotoneOn ω (Ioc 0 R)) :
    IntegrableOn (fun x => ω x / x) (Ioc a b) := by
  have hsub : Icc a b ⊆ Ioc 0 R := fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩
  have hω : IntegrableOn ω (Icc a b) := (hm.mono hsub).integrableOn_isCompact isCompact_Icc
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono (fun _ h => (ha.trans_le h.1).ne')
  simp only [div_eq_mul_inv]
  exact (hω.mul_continuousOn hi isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- The two one-shell estimates used in MA §4.1 and §5, before taking any infinite sum. -/
theorem dini_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (hm : MonotoneOn ω (Ioc 0 R)) :
    ω a * Real.log (b / a) ≤ (∫ t in Ioc a b, ω t / t) ∧
      (∫ t in Ioc a b, ω t / t) ≤ ω b * Real.log (b / a) := by
  have hbp := ha.trans_le hab
  have hsub : Ioc a b ⊆ Ioc 0 R := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hf := integrable_dini_away ha hb hm
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc a b) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono (fun _ h => (ha.trans_le h.1).ne')
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← integral_inv_of_pos ha hbp, intervalIntegral.integral_of_le hab,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on (hi.const_mul _) hf measurableSet_Ioc fun t ht => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hm ⟨ha, hab.trans hb⟩ (hsub ht) ht.1.le)
      (inv_nonneg.mpr (hsub ht).1.le)
  · refine setIntegral_mono_on hf (hi.const_mul _) measurableSet_Ioc fun t ht => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hm (hsub ht) ⟨hbp, hb⟩ ht.2)
      (inv_nonneg.mpr (hsub ht).1.le)

private theorem geometric_shell (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (i : ℕ) :
    ω (R * q ^ (i+1)) * |Real.log q| ≤
        (∫ t in Ioc (R * q ^ (i+1)) (R * q ^ i), ω t / t) ∧
      (∫ t in Ioc (R * q ^ (i+1)) (R * q ^ i), ω t / t) ≤
        ω (R * q ^ i) * |Real.log q| := by
  have hlog : Real.log (R * q ^ i / (R * q ^ (i+1))) = |Real.log q| := by
    rw [pow_succ, ← mul_assoc, div_mul_eq_div_div, div_self (scale_mem hR hq h1 i).1.ne',
      one_div, Real.log_inv, abs_of_neg (Real.log_neg hq h1)]
  rw [← hlog]
  exact dini_annulus (scale_mem hR hq h1 (i+1)).1
    (scales_antitone hR hq h1 (Nat.le_succ i)) (scale_mem hR hq h1 i).2 hm

/-- MA §4.1, with R = C s₀, q = τ. The coefficient is precisely 1/|log τ|. -/
theorem dini_geometric_sum (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (hnn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    (hd : IntegrableOn (fun t => ω t / t) (Ioc 0 R)) :
    Summable (fun i : ℕ => ω (R * q ^ i)) ∧
      (∑' i : ℕ, ω (R * q ^ i)) ≤ ω R + (∫ t in Ioc 0 R, ω t / t) / |Real.log q| := by
  let s := fun i : ℕ => Ioc (R * q ^ (i+1)) (R * q ^ i)
  let J := fun i : ℕ => ∫ t in s i, ω t / t
  have hi : HasSum J (∫ t in Ioc 0 R, ω t / t) := by
    rw [← annuli_cover hR hq h1] at hd ⊢
    exact hasSum_integral_iUnion (s := s) (fun _ => measurableSet_Ioc)
      (scales_antitone hR hq h1).pairwise_disjoint_on_Ioc_succ hd
  have hl : 0 < |Real.log q| := abs_pos.mpr (Real.log_neg hq h1).ne
  have hu : ∀ i : ℕ, ω (R * q ^ (i+1)) ≤ J i / |Real.log q| :=
    fun i => (le_div_iff₀ hl).2 (geometric_shell hR hq h1 hm i).1
  have hJ : Summable (fun i => J i / |Real.log q|) := hi.summable.div_const _
  have hs : Summable (fun i : ℕ => ω (R * q ^ (i+1))) :=
    Summable.of_nonneg_of_le (fun i => hnn _ (scale_mem hR hq h1 (i+1))) hu hJ
  have ht : Summable (fun i : ℕ => ω (R * q ^ i)) := (summable_nat_add_iff 1).mp hs
  refine ⟨ht, ?_⟩
  rw [ht.tsum_eq_zero_add, pow_zero, mul_one]
  refine add_le_add le_rfl ?_
  simpa only [tsum_div_const, hi.tsum_eq] using hs.tsum_le_tsum hu hJ

/-- Exact equivalence for nonnegative, nondecreasing moduli. -/
theorem dini_iff_summable_geometric (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (hnn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) :
    IntegrableOn (fun t => ω t / t) (Ioc 0 R) ↔ Summable (fun i : ℕ => ω (R * q ^ i)) := by
  refine ⟨fun hd => (dini_geometric_sum hR hq h1 hm hnn hd).1, fun hs => ?_⟩
  rw [← annuli_cover hR hq h1]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun i => integrable_dini_away (scale_mem hR hq h1 (i+1)).1
      (scale_mem hR hq h1 i).2 hm) ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (hs.mul_right |Real.log q|)
  intro i
  refine le_trans (le_of_eq ?_) (geometric_shell hR hq h1 hm i).2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t ∈ Ioc 0 R :=
    ⟨(scale_mem hR hq h1 (i+1)).1.trans ht.1, ht.2.trans (scale_mem hR hq h1 i).2⟩
  exact Real.norm_of_nonneg (div_nonneg (hnn _ ht') ht'.1.le)

/-- MA §5, the divergence at the centre for every smaller starting radius R. -/
theorem tendsto_twice_dyadic_sum_of_not_dini {r₀ : ℝ} (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀)) :
    Tendsto (fun N : ℕ => 2 * ∑ i ∈ Finset.range (N+1), ω (R * (1/2) ^ i)) atTop atTop := by
  have hsub : Ioc 0 R ⊆ Ioc 0 r₀ := Ioc_subset_Ioc_right hle
  have hq : 0 < (1/2 : ℝ) := by norm_num
  have h1 : (1/2 : ℝ) < 1 := by norm_num
  have hnn' : ∀ t ∈ Ioc 0 R, 0 ≤ ω t := fun t ht => hnn t (hsub ht)
  have hdiv : ¬ Summable (fun i : ℕ => ω (R * (1/2) ^ i)) := by
    intro hs
    apply hd
    have hsmall := (dini_iff_summable_geometric hR hq h1 (hm.mono hsub) hnn').2 hs
    exact (hsmall.union (integrable_dini_away hR le_rfl hm)).mono_set Ioc_subset_Ioc_union_Ioc
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => hnn' _ (scale_mem hR hq h1 i))).mp hdiv
  exact (hlim.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)

/-- MA §5, L2200. No differentiability or strict increase of the modulus is needed. -/
theorem concave_scale_min {r₀ r d : ℝ} (hm : MonotoneOn ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hr : r ∈ Ioc 0 r₀) (hd : d ∈ Icc 0 r₀) :
    ω r * min 1 (d / r) ≤ ω d := by
  rcases le_total d r with h | h
  · have hle := (div_le_one hr.1).2 h
    have hconc := hc.2 (Ioc_subset_Icc_self hr) (left_mem_Icc.mpr (hr.1.le.trans hr.2))
      (div_nonneg hd.1 hr.1.le) (sub_nonneg.mpr hle) (add_sub_cancel _ _)
    rw [min_eq_right hle, mul_comm]
    simpa only [smul_eq_mul, hz, mul_zero, add_zero, div_mul_cancel₀ _ hr.1.ne'] using hconc
  · rw [min_eq_left ((one_le_div hr.1).2 h), mul_one]
    exact hm (Ioc_subset_Icc_self hr) hd h

private theorem sparse_sum_bound {S T : Finset ℕ} {f : ℕ → ℝ} {D : ℝ} {n : ℕ}
    (hsub : T ⊆ S) (hcard : T.card ≤ n) (hzero : ∀ i ∈ S, i ∉ T → f i = 0)
    (hD : 0 ≤ D) (hb : ∀ i, |f i| ≤ D) :
    |∑ i ∈ S, f i| ≤ n • D := by
  rw [← Finset.sum_subset hsub hzero]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans (nsmul_le_nsmul_left hD hcard))

/-- MA §5, L2195–2203. Uniform bounds and a common modulus for the annular sum B_N,
for arbitrary finite sets of scales. The radius function can be arbitrary off the chart. -/
theorem annular_modulus {X : Type*} [PseudoMetricSpace X] {r₀ C : ℝ}
    (hm : MonotoneOn ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hR : R ∈ Ioc 0 r₀) (hq : 0 < q) (h1 : q < 1) (ρ : X → ℝ) (β : ℕ → X → ℝ)
    (hsupp : ∀ i x, β i x ≠ 0 → ρ x ∈ Ioc (R * q ^ (i+1)) (R * q ^ i))
    (hb : ∀ i x, |β i x| ≤ C)
    (hl : ∀ i x y, |β i x - β i y| ≤ C * (dist x y / (R * q ^ i)))
    (S : Finset ℕ) (x y : X) (hd : dist x y ≤ r₀) :
    |∑ i ∈ S, ω (R * q ^ i) * β i x| ≤ C * ω R ∧
      |(∑ i ∈ S, ω (R * q ^ i) * β i x) - (∑ i ∈ S, ω (R * q ^ i) * β i y)| ≤
        4 * C * ω (dist x y) := by
  classical
  let T := fun z => S.filter (fun i => β i z ≠ 0)
  have hcard (z) : (T z).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    by_contra hij
    exact Set.disjoint_left.1 ((scales_antitone hR.1 hq h1).pairwise_disjoint_on_Ioc_succ hij)
      (hsupp i z (Finset.mem_filter.1 hi).2) (hsupp j z (Finset.mem_filter.1 hj).2)
  have hzero (z) (i) (hi : i ∈ S) (ht : i ∉ T z) : β i z = 0 := by
    by_contra he
    exact ht (Finset.mem_filter.2 ⟨hi, he⟩)
  have hn {t} (ht : t ∈ Icc 0 r₀) : 0 ≤ ω t :=
    hz ▸ hm (left_mem_Icc.mpr (hR.1.le.trans hR.2)) ht ht.1
  have hscale (i) : R * q ^ i ∈ Ioc 0 r₀ :=
    Ioc_subset_Ioc_right hR.2 (scale_mem hR.1 hq h1 i)
  have hn' (i) := hn (Ioc_subset_Icc_self (hscale i))
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 x)
  have hdist : dist x y ∈ Icc 0 r₀ := ⟨dist_nonneg, hd⟩
  constructor
  · have hnn := hn (Ioc_subset_Icc_self hR)
    rw [← one_nsmul (C * ω R)]
    refine sparse_sum_bound (Finset.filter_subset _ _) (hcard x) ?_ (mul_nonneg hC hnn) ?_
    · intro i hi ht
      rw [hzero x i hi ht, mul_zero]
    · intro i
      rw [abs_mul, abs_of_nonneg (hn' i), mul_comm]
      exact mul_le_mul (hb i x)
        (hm (Ioc_subset_Icc_self (hscale i)) (Ioc_subset_Icc_self hR)
          (scale_mem hR.1 hq h1 i).2) (hn' i) hC
  · have hcard₂ : (T x ∪ T y).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard x) (hcard y))
    have hsub : T x ∪ T y ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hC₂ : 0 ≤ 2 * C := mul_nonneg zero_le_two hC
    have heq : 4 * C * ω (dist x y) = (2 : ℕ) • (2 * C * ω (dist x y)) := by
      rw [two_nsmul, ← two_mul, ← mul_assoc, ← mul_assoc]
      norm_num
    rw [← Finset.sum_sub_distrib, heq]
    refine sparse_sum_bound hsub hcard₂ ?_ (mul_nonneg hC₂ (hn hdist)) ?_
    · intro i hi ht
      rw [hzero x i hi (fun hx => ht (Finset.mem_union_left _ hx)),
        hzero y i hi (fun hy => ht (Finset.mem_union_right _ hy)), sub_self]
    · intro i
      have hmin : |β i x - β i y| ≤ 2 * C * min 1 (dist x y / (R * q ^ i)) := by
        rw [mul_min_of_nonneg _ _ hC₂, mul_one, two_mul]
        exact le_min ((abs_sub _ _).trans (add_le_add (hb i x) (hb i y)))
          ((hl i x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
            (div_nonneg dist_nonneg (hscale i).1.le)))
      rw [← mul_sub, abs_mul, abs_of_nonneg (hn' i)]
      refine (mul_le_mul_of_nonneg_left hmin (hn' i)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (concave_scale_min hm hc hz (hscale i) hdist) hC₂

private theorem log_diff_upper {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    Real.log a - Real.log b ≤ 2 * |a - b| := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have ha' := hp.trans_le ha
  have hb' := hp.trans_le hb
  rw [← Real.log_div ha'.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
  rw [div_sub_one hb'.ne', div_le_iff₀ hb']
  calc
    _ ≤ |a - b| := le_abs_self _
    _ = 2 * |a - b| * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two (abs_nonneg _))

private theorem log_diff_abs {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| :=
  abs_sub_le_iff.2 ⟨log_diff_upper ha hb, (abs_sub_comm b a) ▸ log_diff_upper hb ha⟩

/-- MA §5, L2207–2212. The choice of δ precedes the cutoffs, truncation and evaluation points.
The absolute perturbation estimate places every first eigenvalue in [1/2, 3/2]. -/
theorem exists_delta_annular_log_modulus {r₀ : ℝ} (C : ℝ)
    (hm : MonotoneOn ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hR : R ∈ Ioc 0 r₀) (hq : 0 < q) (h1 : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (β : ℕ → X → ℝ),
      (∀ i x, β i x ≠ 0 → ρ x ∈ Ioc (R * q ^ (i+1)) (R * q ^ i)) →
      (∀ i x, |β i x| ≤ C) →
      (∀ i x y, |β i x - β i y| ≤ C * (dist x y / (R * q ^ i))) →
      ∀ (S : Finset ℕ) (x : X),
      let B := fun z => ∑ i ∈ S, ω (R * q ^ i) * β i z
      |δ * B x| ≤ 1/2 ∧ |Real.log (1 + δ * B x)| ≤ 1 ∧
        ∀ y : X, dist x y ≤ r₀ →
          |Real.log (1 + δ * B x) - Real.log (1 + δ * B y)| ≤ ω (dist x y) := by
  let A := max 1 (max (C * ω R) (4 * C))
  let δ := (2 * A)⁻¹
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ : 0 < δ := inv_pos.mpr (mul_pos zero_lt_two hA)
  have hδ' := mul_pos zero_lt_two hδ
  have hnorm : 2 * δ * A = 1 := by
    rw [mul_comm 2 δ, mul_assoc]
    exact inv_mul_cancel₀ (mul_pos zero_lt_two hA).ne'
  refine ⟨δ, hδ, ?_⟩
  intro X inst ρ β hsupp hb hl S x B
  have hbound (z : X) : |δ * B z| ≤ 1/2 := by
    have h := (annular_modulus hm hc hz hR hq h1 ρ β hsupp hb hl S z z
      (by rw [dist_self]; exact hR.1.le.trans hR.2)).1
    have hBA : |B z| ≤ A := h.trans ((le_max_left _ _).trans (le_max_right _ _))
    rw [abs_mul, abs_of_pos hδ, le_div_iff₀ zero_lt_two, mul_comm _ 2, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hBA hδ'.le).trans hnorm.le
  have hhalf (z : X) : 1/2 ≤ 1 + δ * B z := by
    rw [← sub_le_iff_le_add', show (1 : ℝ)/2 - 1 = -(1/2) by norm_num]
    exact (abs_le.1 (hbound z)).1
  refine ⟨hbound x, ?_, ?_⟩
  · have h := log_diff_abs (hhalf x) (by norm_num : (1 : ℝ)/2 ≤ 1)
    rw [Real.log_one, sub_zero, add_sub_cancel_left] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hbound x) zero_le_two).trans (by norm_num))
  · intro y hd
    refine (log_diff_abs (hhalf x) (hhalf y)).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hδ, ← mul_assoc]
    have hn : 0 ≤ ω (dist x y) := hz ▸ hm (left_mem_Icc.mpr (hR.1.le.trans hR.2))
      ⟨dist_nonneg, hd⟩ dist_nonneg
    have h := (annular_modulus hm hc hz hR hq h1 ρ β hsupp hb hl S x y hd).2
    have h4 : 4 * C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    have hBA : |B x - B y| ≤ A * ω (dist x y) := h.trans (mul_le_mul_of_nonneg_right h4 hn)
    exact (mul_le_mul_of_nonneg_left hBA hδ'.le).trans (by rw [← mul_assoc, hnorm, one_mul])

end MAKH
