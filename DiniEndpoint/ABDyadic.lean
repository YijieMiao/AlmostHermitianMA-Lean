module

public import MAKH.Modulus
public import MAKH.RawGauge

@[expose] public section

/-!
# Summing the consecutive-scale errors for ordinary Dini data

The index `j` in `beta` starts at zero and represents step `j+1`.
The top radius in the elliptic comparison is `D*r`.  The term
`(t * mu ω t / r)^(1/3)` is summed by keeping the dyadic ratio,
not by assuming Dini integrability of a fractional power of the modulus.
-/

open Filter Set Topology MeasureTheory
noncomputable section

namespace MAKH.ABDyadic

variable {ω : ℝ → ℝ} {R D r : ℝ}

/-- Smoothing cost at scale t. -/
def mu (ω : ℝ → ℝ) (t : ℝ) : ℝ := ω (√t) + t ^ (1/4 : ℝ)

/-- A single comparison error, with scales ordered from smallest to largest. -/
def beta (ω : ℝ → ℝ) (D r : ℝ) (N j : ℕ) : ℝ :=
  let t := D*r*(1/2:ℝ)^(N-1-j)
  mu ω t + (t * mu ω t / r) ^ (1/3:ℝ)

/-- A majorant for every finite sum, including the cost at the largest scale. -/
def bound (ω : ℝ → ℝ) (D r : ℝ) : ℝ :=
  mu ω (D*r) + (∫ t in Ioc 0 (D*r), mu ω t / t) / Real.log 2 +
    (D * mu ω (D*r)) ^ (1/3:ℝ) / (1 - (1/2:ℝ)^(1/3:ℝ))

private theorem sqrt_mem (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioc 0 (R^2)) :
    √t ∈ Ioc 0 R :=
  ⟨Real.sqrt_pos.mpr ht.1, Real.sqrt_le_iff.mpr ⟨hR.le,ht.2⟩⟩

theorem mu_mono (hR : 0 < R) (hm : MonotoneOn ω (Ioc 0 R)) :
    MonotoneOn (mu ω) (Ioc 0 (R^2)) := by
  intro x hx y hy hxy
  exact add_le_add (hm (sqrt_mem hR hx) (sqrt_mem hR hy) (Real.sqrt_le_sqrt hxy))
    (Real.rpow_le_rpow hx.1.le hxy (by norm_num))

theorem mu_pos (hR : 0 < R) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    {t : ℝ} (ht : t ∈ Ioc 0 (R^2)) : 0 < mu ω t :=
  add_pos_of_nonneg_of_pos (hn _ (sqrt_mem hR ht)) (Real.rpow_pos_of_pos ht.1 _)

private theorem scale_mem {T : ℝ} (hT : 0 < T) (i : ℕ) :
    T * (1/2:ℝ)^i ∈ Ioc 0 T :=
  ⟨by positivity,mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem beta_nonneg (hR : 0 < R) (hD : 0 < D) (hr : 0 < r) (hle : D*r ≤ R^2)
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) (N j : ℕ) : 0 ≤ beta ω D r N j := by
  have h := scale_mem (mul_pos hD hr) (N - 1 - j)
  have hp := mu_pos hR hn (Ioc_subset_Ioc_right hle h)
  exact add_nonneg hp.le (Real.rpow_nonneg (div_nonneg (mul_nonneg h.1.le hp.le) hr.le) _)

/-- Dini summability for the cost evaluated at the square root of the time scale. -/
theorem mu_dini (hR : 0 < R) (hm : MonotoneOn ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) (hd : DiniAt ω R 1) :
    DiniAt (mu ω) (R^2) 1 := by
  have hR2 : 0 < R^2 := by positivity
  have hs := (dini_geometric_sum hR (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2))
    ((Real.sqrt_lt (by norm_num) zero_le_one).mpr (by norm_num)) hm hn (dini_one.mp hd)).1
  have hq : (1/2:ℝ)^(1/4:ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hg := (summable_geometric_of_lt_one (by positivity) hq).mul_left ((R^2)^(1/4:ℝ))
  apply dini_one.mpr
  apply (dini_iff_summable_geometric hR2 (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (mu_mono hR hm) (fun _ h => (mu_pos hR hn h).le)).mpr
  apply (hs.add hg).congr
  intro i
  have dist (a : ℝ) : ((1/2:ℝ)^i)^a = ((1/2:ℝ)^a)^i := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (i:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  dsimp only [mu]
  rw [Real.sqrt_mul hR2.le, Real.sqrt_sq hR.le, Real.mul_rpow hR2.le (by positivity),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, dist (1/2), dist (1/4)]

/-- The real cube-root cost at the ith scale is bounded by a geometric sequence. -/
private theorem root_cost (hR : 0 < R) (hD : 0 < D) (hr : 0 < r) (hle : D*r ≤ R^2)
    (hm : MonotoneOn ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) (i : ℕ) :
    let t := D*r*(1/2:ℝ)^i
    (t * mu ω t / r) ^ (1/3:ℝ) ≤
      (D * mu ω (D*r)) ^ (1/3:ℝ) * ((1/2:ℝ)^(1/3:ℝ))^i := by
  let t := D*r*(1/2:ℝ)^i
  have ht : t ∈ Ioc 0 (D*r) := scale_mem (mul_pos hD hr) i
  have hx := Ioc_subset_Ioc_right hle ht
  have hy : D*r ∈ Ioc 0 (R^2) := ⟨mul_pos hD hr,hle⟩
  have hn' := (mu_pos hR hn hx).le
  have hn'' := (mu_pos hR hn hy).le
  have hu : t * mu ω t / r ≤ (D * mu ω (D*r)) * (1/2:ℝ)^i := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mu_mono hR hm hx hy ht.2) ht.1.le) hr.le).trans_eq ?_
    apply (div_eq_iff hr.ne').mpr
    dsimp [t]
    ring
  refine (Real.rpow_le_rpow (div_nonneg (mul_nonneg ht.1.le hn') hr.le) hu
    (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hD.le hn'') (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (i:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

/-- Explicit finite-sum estimate, with a right side independent of the number of steps. -/
theorem sum_le_bound (hR : 0 < R) (hD : 0 < D) (hr : 0 < r) (hle : D*r ≤ R^2)
    (hm : MonotoneOn ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    (hd : DiniAt ω R 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, beta ω D r N j) ≤ bound ω D r := by
  have hT := mul_pos hD hr
  have hsub : Ioc (0:ℝ) (D*r) ⊆ Ioc 0 (R^2) := Ioc_subset_Ioc_right hle
  have hi := (dini_one.mp (mu_dini hR hm hn hd)).mono_set hsub
  obtain ⟨hs,hb⟩ := dini_geometric_sum hT (by norm_num : (0:ℝ)<1/2) (by norm_num)
    ((mu_mono hR hm).mono hsub) (fun _ h => (mu_pos hR hn (hsub h)).le) hi
  have hlog : |Real.log (1/2)| = Real.log 2 := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  rw [hlog] at hb
  let t := fun i : ℕ => D*r*(1/2:ℝ)^i
  let F := fun i : ℕ => mu ω (t i) + (t i * mu ω (t i) / r) ^ (1/3:ℝ)
  change (∑ j ∈ Finset.range N, F (N - 1 - j)) ≤ _
  rw [Finset.sum_range_reflect]
  dsimp only [F, bound]
  rw [Finset.sum_add_distrib]
  refine add_le_add ((hs.sum_le_tsum _ fun i _ => (mu_pos hR hn (hsub (scale_mem hT i))).le).trans hb) ?_
  refine (Finset.sum_le_sum (fun i _ => root_cost hR hD hr hle hm hn i)).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv _ (1 - _)]
  have hq : (1/2:ℝ)^(1/3:ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hq0 : 0 ≤ (1/2:ℝ)^(1/3:ℝ) := by positivity
  have hs' := summable_geometric_of_lt_one hq0 hq
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (mul_nonneg hD.le (mu_pos hR hn ⟨hT,hle⟩).le) _)
  rw [← tsum_geometric_of_lt_one hq0 hq]
  exact hs'.sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)

private theorem scaled_tendsto (hD : 0 < D) :
    Tendsto (fun r : ℝ => D*r) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul D, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos hD hr

/-- The uniform upper bound tends to zero for each fixed D > 0. -/
theorem bound_tendsto_zero (hR : 0 < R) (hD : 0 < D) (hm : MonotoneOn ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) (hd : DiniAt ω R 1) :
    Tendsto (bound ω D) (𝓝[>] 0) (𝓝 0) := by
  have hR2 : 0 < R^2 := by positivity
  have hi := dini_one.mp (mu_dini hR hm hn hd)
  have hμ := dini_limit_zero hR2 (mu_mono hR hm) (fun _ h => (mu_pos hR hn h).le) hi
  have ht := hμ.comp (scaled_tendsto hD)
  have hprim := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (f := fun t => mu ω t / t)
      (a := (0:ℝ)) (by finiteness)).mpr hi) (0:ℝ) (left_mem_Icc.mpr hR2.le)
  have hmem : Icc (0:ℝ) (R^2) ∈ 𝓝[>] (0:ℝ) :=
    mem_of_superset (Ioc_mem_nhdsGT hR2) Ioc_subset_Icc_self
  have hlim : Tendsto (fun r : ℝ => ∫ t in Ioc 0 (D*r), mu ω t / t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Ioc_self, setIntegral_empty] using
      (hprim.tendsto.mono_left (nhdsWithin_le_of_mem hmem)).comp (scaled_tendsto hD)
  have hroot : Tendsto (fun r : ℝ => (D * mu ω (D*r))^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)
    simpa only [Function.comp_def, mul_zero, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (hc.tendsto (D * 0)).comp (ht.const_mul D)
  unfold bound
  simpa only [Function.comp_def, zero_div, add_zero] using
    (ht.add (hlim.div_const (Real.log 2))).add (hroot.div_const (1 - (1/2:ℝ)^(1/3:ℝ)))

/-- Uniform smallness over all finite chains, from the ordinary Dini integral alone. -/
theorem sum_small (hR : 0 < R) (hD : 0 < D) (hm : MonotoneOn ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) (hd : DiniAt ω R 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ N : ℕ, (∑ j ∈ Finset.range N, beta ω D r N j) < ε := by
  have ht := bound_tendsto_zero hR hD hm hn hd
  have hT := (scaled_tendsto hD).eventually (Ioc_mem_nhdsGT (by positivity : 0 < R^2))
  filter_upwards [self_mem_nhdsWithin, hT, ht.eventually (gt_mem_nhds hε)] with r hr hr' hv N
  exact (sum_le_bound hR hD hr hr'.2 hm hn hd N).trans_lt hv

/-- The supremum of oscillations over a family, with the value zero allowed
even when the family is empty. -/
def oscillation {X ι : Type*} [PseudoMetricSpace X] (f : ι → X → ℝ) (s : ℝ) : ℝ :=
  sSup (insert 0 {z : ℝ | ∃ i x y, dist x y ≤ s ∧ z = |f i x - f i y|})

section Family
variable {X ι : Type*} [PseudoMetricSpace X] {Ω : ℝ → ℝ}
  {F : ι → X → ℝ} {b : ι → ℝ} {G : X → ℝ} {C : ℝ}

/-- Relative log densities with individual constants and a common change of volume. -/
def logs (F : ι → X → ℝ) (b : ι → ℝ) (G : X → ℝ) : ι → X → ℝ :=
  fun i x => F i x + b i - G x

private theorem osc_le {f : ι → X → ℝ} {s a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i x y, dist x y ≤ s → |f i x - f i y| ≤ a) :
    oscillation f s ≤ a := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro z (rfl | ⟨i,x,y,hxy,rfl⟩)
  · exact ha
  · exact h i x y hxy

private theorem osc_bdd {f : ι → X → ℝ} {s a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i x y, dist x y ≤ s → |f i x - f i y| ≤ a) :
    BddAbove (insert 0 {z : ℝ | ∃ i x y, dist x y ≤ s ∧ z = |f i x - f i y|}) := by
  refine ⟨a, ?_⟩
  rintro z (rfl | ⟨i,x,y,hxy,rfl⟩)
  · exact ha
  · exact h i x y hxy

/-- Monotonicity, nonnegativity, and ordinary Dini integrability of the actual
common log-density modulus from the original data hypothesis. The additive
constant b may depend arbitrarily on the member of the family. -/
theorem logs_dini (hR : 0 < R) (hC : 0 ≤ C) (hm : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hd : DiniAt Ω R 1)
    (hF : ∀ i, IsDataModulus (F i) Ω R)
    (hG : ∀ x y, |G x - G y| ≤ C * dist x y) (b : ι → ℝ) :
    let ω := oscillation (logs F b G)
    MonotoneOn ω (Ioc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 ≤ ω t) ∧
    (∀ t ∈ Ioc 0 R, ω t ≤ Ω t + C*t) ∧ DiniAt ω R 1 := by
  let f := logs F b G
  let w := oscillation f
  have hbase (s) (hs : s ∈ Ioc 0 R) : 0 ≤ Ω s + C*s :=
    add_nonneg (hn s (Ioc_subset_Icc_self hs)) (mul_nonneg hC hs.1.le)
  have hinc (s) (hs : s ∈ Ioc 0 R) (i : ι) (x y : X) (h : dist x y ≤ s) :
      |f i x - f i y| ≤ Ω s + C*s := by
    have hxy := h.trans hs.2
    calc
      _ = |(F i x - F i y) - (G x - G y)| := by
        dsimp only [f,logs]
        rw [sub_sub_sub_comm,add_sub_add_right_eq_sub]
      _ ≤ |F i x - F i y| + |G x - G y| := abs_sub _ _
      _ ≤ _ := add_le_add (((hF i).2.2.2.2.2.2 x y hxy).trans
          (hm ⟨dist_nonneg,hxy⟩ (Ioc_subset_Icc_self hs) h))
        ((hG x y).trans (mul_le_mul_of_nonneg_left h hC))
  have hb (s) (hs : s ∈ Ioc 0 R) := osc_bdd (hbase s hs) (hinc s hs)
  have hpos (s) (hs : s ∈ Ioc 0 R) : 0 ≤ w s :=
    le_csSup (hb s hs) (Set.mem_insert _ _)
  have hmono : MonotoneOn w (Ioc 0 R) := by
    intro s _ t ht hst
    apply osc_le (hpos t ht)
    intro i x y hxy
    exact le_csSup (hb t ht) (.inr ⟨i,x,y,hxy.trans hst,rfl⟩)
  have hbd (s) (hs : s ∈ Ioc 0 R) : w s ≤ Ω s + C*s :=
    osc_le (hbase s hs) (hinc s hs)
  refine ⟨hmono,hpos,hbd,dini_one.mpr ?_⟩
  have hp : 0 < (1/2:ℝ) := by norm_num
  have hp' : (1/2:ℝ) < 1 := by norm_num
  apply (dini_iff_summable_geometric hR hp hp' hmono hpos).mpr
  have hs := (dini_geometric_sum hR hp hp' (hm.mono Ioc_subset_Icc_self)
    (fun t ht => hn t (Ioc_subset_Icc_self ht)) (dini_one.mp hd)).1
  have hg := ((summable_geometric_of_lt_one hp.le hp').mul_left R).mul_left C
  exact (hs.add hg).of_nonneg_of_le
    (fun i => hpos _ (scale_mem hR i)) (fun i => hbd _ (scale_mem hR i))

/-- Ordinary Dini data suffice for all lengths of the chain, using the actual
oscillation of the log densities. -/
theorem family_sum_small (hR : 0 < R) (hD : 0 < D) (hC : 0 ≤ C)
    (hm : MonotoneOn Ω (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    (hd : DiniAt Ω R 1) (hF : ∀ i, IsDataModulus (F i) Ω R)
    (hG : ∀ x y, |G x - G y| ≤ C * dist x y) (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      (∑ j ∈ Finset.range N, beta (oscillation (logs F b G)) D r N j) < ε := by
  obtain ⟨hm',hn',_,hi⟩ := logs_dini hR hC hm hn hd hF hG b
  exact sum_small hR hD hm' hn' hi hε


/-- Doubling for the smoothed modulus is a consequence of midpoint subdivision.
Only an oscillation bound at the smaller radius is needed. -/
theorem mu_double {t A : ℝ} {f : ι → X → ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (h : ∀ i x y, dist x y ≤ √t → |f i x - f i y| ≤ A)
    (hmid : ∀ x y : X, dist x y ≤ √(2*t) →
      ∃ z : X, dist x z ≤ dist x y / 2 ∧ dist z y ≤ dist x y / 2) :
    mu (oscillation f) (2*t) ≤ 2 * mu (oscillation f) t := by
  have hb := osc_bdd hA h
  have hn : 0 ≤ oscillation f (√t) := le_csSup hb (Set.mem_insert _ _)
  rw [mu,mu,mul_add]
  refine add_le_add (osc_le (by positivity) ?_) ?_
  · intro i x y hxy
    obtain ⟨z,hx,hy⟩ := hmid x y hxy
    have h' : dist x y / 2 ≤ √t := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      refine hxy.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      rw [mul_pow,Real.sq_sqrt ht]
      linarith
    rw [two_mul]
    exact (abs_sub_le (f i x) (f i z) (f i y)).trans
      (add_le_add (le_csSup hb (.inr ⟨i,x,z,hx.trans h',rfl⟩))
        (le_csSup hb (.inr ⟨i,z,y,hy.trans h',rfl⟩)))
  · rw [Real.mul_rpow zero_le_two ht]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg ht _)

end Family

end MAKH.ABDyadic
