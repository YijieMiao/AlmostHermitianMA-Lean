module

public import MAKH.Dyadic
public import MAKH.Envelope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Continuous-variable construction of θ₀ (MA, proof of lemma gauge)

The Lean index i starts at zero and corresponds to j = i + 1 in the paper.
We choose the cutoffs small enough that ρ(rᵢ) itself is summable. This proves
pointwise convergence even at the right endpoint, before interchanging the
sum and integral. No continuity of ρ is assumed.
-/

open Filter Set Topology MeasureTheory

namespace MAKH

open Envelope

noncomputable def rawGauge (ρ : ℝ → ℝ) (r : ℕ → ℝ) (t : ℝ) :=
  ∑' i, min (ρ t) (ρ (r i))

variable {ρ : ℝ → ℝ} {R : ℝ}

/-- Monotonicity upgrades decay along dyadic scales to the full right limit. -/
theorem dini_limit_zero (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R)) :
    Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
  have hs : Summable (fun n ↦ ρ (scale R n)) :=
    (dini_geometric_sum hR (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hm hn hi).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn'⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hε)).exists
  have hx : scale R n ∈ Ioc 0 R :=
    ⟨scale_pos hR _, by simpa [scale] using scale_anti hR (Nat.zero_le n)⟩
  filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
  have ht' : t ∈ Ioc 0 R := ⟨ht.1, ht.2.le.trans hx.2⟩
  rw [dist_zero_right, Real.norm_of_nonneg (hn _ ht')]
  exact (hm ht' hx ht.2.le).trans_lt hn'

private theorem raw_integrable (hm : MonotoneOn ρ (Ioc 0 R))
    (hp : ∀ t ∈ Ioc 0 R, 0 < ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R))
    {s : ℝ} (hs : s ∈ Ioc 0 R) :
    IntegrableOn (fun t ↦ min (ρ t) (ρ s) / t) (Ioc 0 R) := by
  refine Integrable.mono' hi ?_ ?_
  · exact (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc hm).min
      aemeasurable_const).div aemeasurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_pos (lt_min (hp _ ht) (hp _ hs)) ht.1).le]
    exact div_le_div_of_nonneg_right (min_le_left _ _) ht.1.le

theorem raw_cutoffs (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hp : ∀ t ∈ Ioc 0 R, 0 < ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ i, r i ∈ Ioc 0 R ∧ r i ≤ (1/2 : ℝ)^(i+1) ∧ ρ (r i) ≤ (1/2 : ℝ)^(i+1) ∧
        (∫ t in Ioc 0 R, min (ρ t) (ρ (r i)) / t) ≤ (1/2 : ℝ)^(i+1) := by
  have hn := fun t ht ↦ (hp t ht).le
  have hx : ∀ n, scale R n ∈ Ioc 0 R := fun n ↦
    ⟨scale_pos hR _, by simpa [scale] using scale_anti hR (Nat.zero_le n)⟩
  have hs : Summable (fun n ↦ ρ (scale R n)) :=
    (dini_geometric_sum hR (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hm hn hi).1
  let F := fun n t ↦ min (ρ t) (ρ (scale R n)) / t
  have ht : Tendsto (fun n ↦ ∫ t in Ioc 0 R, F n t) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
      (fun t ↦ ρ t / t) (fun n ↦ (raw_integrable hm hp hi (hx n)).aestronglyMeasurable) hi
    suffices hh : Tendsto (fun n ↦ ∫ t in Ioc 0 R, F n t) atTop
        (𝓝 (∫ _t in Ioc 0 R, (0 : ℝ))) by simpa using hh
    apply h
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm
      unfold F
      rw [Real.norm_of_nonneg (div_pos (lt_min (hp _ htm) (hp _ (hx n))) htm.1).le]
      exact div_le_div_of_nonneg_right (min_le_left _ _) htm.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm
      simpa only [F, min_eq_right (hn _ htm), zero_div] using
        (((tendsto_const_nhds (x := ρ t)).min hs.tendsto_atTop_zero).div_const t)
  have ex (i : ℕ) : ∃ N, ∀ n ≥ N, scale R n ≤ (1/2 : ℝ)^(i+1) ∧
      ρ (scale R n) ≤ (1/2 : ℝ)^(i+1) ∧ (∫ t in Ioc 0 R, F n t) ≤ (1/2 : ℝ)^(i+1) := by
    have hb : 0 < (1/2 : ℝ)^(i+1) := by positivity
    exact eventually_atTop.mp (((scale_zero (R := R)).eventually (ge_mem_nhds hb)).and
      ((hs.tendsto_atTop_zero.eventually (ge_mem_nhds hb)).and
        (ht.eventually (ge_mem_nhds hb))))
  choose N hN using ex
  let k := fun i ↦ i + (Finset.range (i+1)).sup N
  have hk : StrictMono k := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono (Finset.range_mono
      (Nat.add_le_add_right hij.le 1)))
  refine ⟨fun i ↦ scale R (k i), ?_, scale_zero.comp hk.tendsto_atTop, fun i ↦ ⟨hx _, hN i _ ?_⟩⟩
  · exact (strictAnti_nat_of_succ_lt (f := scale R) (fun n ↦ by
      rw [scale_succ]; linarith [scale_pos hR n])).comp_strictMono hk
  · exact (Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
      (Nat.le_add_left _ _)

/-- Each of the first N terms equals the original modulus below the Nth cutoff. -/
theorem rawGauge_prefix {r : ℕ → ℝ} (hm : MonotoneOn ρ (Ioc 0 R))
    (hr : Antitone r) (hr' : ∀ i, r i ∈ Ioc 0 R) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioc 0 R) (htN : t ≤ r (N - 1)) :
    ∑ i ∈ Finset.range N, min (ρ t) (ρ (r i)) = (N : ℝ) * ρ t := by
  have he : ∀ i ∈ Finset.range N, min (ρ t) (ρ (r i)) = ρ t := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact min_eq_left (hm ht (hr' i) (htN.trans (hr (by omega))))
  rw [Finset.sum_congr rfl he]
  simp

/-- Tonelli in its summable integral-norm formulation. The sum has a strictly
positive integral: in particular it cannot have Mathlib's default integral
value for a nonintegrable function. -/
theorem rawGauge_integral {r : ℕ → ℝ} (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hp : ∀ t ∈ Ioc 0 R, 0 < ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R))
    (hr : ∀ i, r i ∈ Ioc 0 R)
    (hb : ∀ i, (∫ t in Ioc 0 R, min (ρ t) (ρ (r i)) / t) ≤ (1/2 : ℝ)^(i+1)) :
    IntegrableOn (fun t ↦ rawGauge ρ r t / t) (Ioc 0 R) ∧
    (∫ t in Ioc 0 R, rawGauge ρ r t / t) ≤ 1 := by
  let F := fun i t ↦ min (ρ t) (ρ (r i)) / t
  have hF (i : ℕ) : IntegrableOn (F i) (Ioc 0 R) := raw_integrable hm hp hi (hr i)
  have hpF (i : ℕ) : 0 < ∫ t in Ioc 0 R, F i t := by
    rw [← intervalIntegral.integral_of_le hR.le]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (hF i)) _ hR
    intro t ht
    exact div_pos (lt_min (hp t (Ioo_subset_Ioc_self ht)) (hp _ (hr i))) ht.1
  have hgeo : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ)^(i+1)) 1 := by
    simp_rw [pow_succ]
    convert hasSum_geometric_two.mul_right (1 / 2 : ℝ) using 1
    norm_num
  have hs : Summable (fun i ↦ ∫ t in Ioc 0 R, F i t) :=
    hgeo.summable.of_nonneg_of_le (fun i ↦ (hpF i).le) hb
  have hnorm : Summable (fun i ↦ ∫ t in Ioc 0 R, ‖F i t‖) := by
    refine hs.congr fun i ↦ integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_of_nonneg (div_pos (lt_min (hp t ht) (hp _ (hr i))) ht.1).le).symm
  have he : (∑' i, ∫ t in Ioc 0 R, F i t) = ∫ t in Ioc 0 R, rawGauge ρ r t / t := by
    rw [integral_tsum_of_summable_integral_norm hF hnorm]
    simp_rw [F, tsum_div_const, rawGauge]
  constructor
  · by_contra hbad
    have hz : (∑' i, ∫ t in Ioc 0 R, F i t) = 0 := he.trans (integral_undef hbad)
    exact (ne_of_gt ((hpF 0).trans_le (hs.le_tsum 0 (fun i _ ↦ (hpF i).le)))) hz
  · rw [← he]
    exact (hs.tsum_le_tsum hb hgeo.summable).trans hgeo.tsum_eq.le

/-- The unsmoothed θ₀, with the original summation normalization. -/
theorem rawGauge_exists {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hl : ∀ t ∈ Ioc 0 R, √t ≤ ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, r i ∈ Ioc 0 R ∧ r i ≤ (1/2 : ℝ)^(i+1) ∧
        (∫ t in Ioc 0 R, min (ρ t) (ρ (r i)) / t) ≤ (1/2 : ℝ)^(i+1)) ∧
      (∀ t ∈ Ioc 0 R, Summable (fun i ↦ min (ρ t) (ρ (r i)))) ∧
      MonotoneOn (rawGauge ρ r) (Ioc 0 R) ∧
      IntegrableOn (fun t ↦ rawGauge ρ r t / t) (Ioc 0 R) ∧
      (∫ t in Ioc 0 R, rawGauge ρ r t / t) ≤ 1 ∧
      Tendsto (rawGauge ρ r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t ↦ rawGauge ρ r t / ρ t) (𝓝[>] 0) atTop := by
  have hp : ∀ t ∈ Ioc 0 R, 0 < ρ t := fun t ht ↦ (Real.sqrt_pos.mpr ht.1).trans_le (hl t ht)
  obtain ⟨r, hr, hr0, h⟩ := raw_cutoffs hR hm hp hi
  have hr' (i : ℕ) := (h i).1
  have hmin (i : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 R) : 0 ≤ min (ρ t) (ρ (r i)) :=
    (lt_min (hp _ ht) (hp _ (hr' i))).le
  have hs (t : ℝ) (ht : t ∈ Ioc 0 R) : Summable (fun i ↦ min (ρ t) (ρ (r i))) :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).of_nonneg_of_le
      (fun i ↦ hmin i t ht) (fun i ↦ (min_le_right _ _).trans (h i).2.2.1)
  have hmo : MonotoneOn (rawGauge ρ r) (Ioc 0 R) := fun t ht u hu htu ↦
    (hs t ht).tsum_le_tsum (fun _ ↦ min_le_min (hm ht hu htu) le_rfl) (hs u hu)
  obtain ⟨hI, hb⟩ := rawGauge_integral hR hm hp hi hr' (fun i ↦ (h i).2.2.2)
  refine ⟨r, hr, hr0, fun i ↦ ⟨hr' i, (h i).2.1, (h i).2.2.2⟩, hs, hmo, hI, hb,
    dini_limit_zero hR hmo (fun t ht ↦ tsum_nonneg (fun i ↦ hmin i t ht)) hI, ?_⟩
  refine tendsto_atTop.mpr fun C ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge C
  filter_upwards [Ioo_mem_nhdsGT (hr' (N - 1)).1] with t ht
  have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.le.trans (hr' _).2⟩
  refine (le_div_iff₀ (hp t htR)).mpr ((mul_le_mul_of_nonneg_right hN (hp t htR).le).trans ?_)
  rw [← rawGauge_prefix hm hr.antitone hr' N htR ht.2.le]
  exact (hs _ htR).sum_le_tsum (Finset.range N) (fun i _ ↦ hmin i t htR)

end MAKH
