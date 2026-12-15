module

public import DiniEndpoint.ABSharpScales

@[expose] public section

/-! Summation of the two parts of the log-density increments in Theorem B.
The annular part only needs disjoint supports. The geometric error need
not vanish in the inner balls. -/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian

set_option maxHeartbeats 400000

variable {Ω : ℝ → ℝ} {R r₀ ε C γ : ℝ}

def weight (Ω : ℝ → ℝ) (R ε : ℝ) (j : ℕ) := radius R j * mass Ω R ε j

theorem weight_bounds (hR : 0 < R) (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (j : ℕ) : 0 ≤ weight Ω R ε j ∧ weight Ω R ε j ≤ radius R j * (1+j) := by
  have h := radius_pos hR j
  have h₁ : 0 ≤ ε * ∑ i ∈ Finset.range j, Ω (radius R i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => (hd i).1
  have h₂ : ε * ∑ i ∈ Finset.range j, Ω (radius R i) ≤ (j:ℝ) := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s:=Finset.range j) fun i _ => (hd i).2
  exact ⟨mul_nonneg h.le (add_nonneg zero_le_one h₁),
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) h.le⟩

/-- The factor 16/9 in the manuscript, with a finite tail retained. -/
theorem total_weight (hR : 0 < R) (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (N : ℕ) : ∑ i ∈ Finset.range N, weight Ω R ε i ≤ 16 * R / 9 := by
  let b (j : ℕ) := radius R j * (16/9 + 4*(j:ℝ)/3)
  have hstep (i : ℕ) : b (i+1) - b i = -(radius R i * (1+i)) := by
    simp only [b,radius,pow_succ,Nat.cast_add,Nat.cast_one]
    ring
  have h := Finset.sum_range_sub b N
  simp_rw [hstep] at h
  rw [Finset.sum_neg_distrib] at h
  have h₀ : b 0 = 16*R/9 := by simp [b,radius]; ring
  have hp : 0 ≤ b N := mul_nonneg (radius_pos hR N).le (by positivity)
  refine (Finset.sum_le_sum fun i _ => (weight_bounds hR hd i).2).trans ?_
  linarith only [h,h₀,hp]

theorem weight_summable (hR : 0 < R) (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1) :
    Summable (weight Ω R ε) :=
  summable_of_sum_range_le (fun i => (weight_bounds hR hd i).1) (total_weight hR hd)

theorem radius_tends (hR : 0 < R) : Tendsto (radius R) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => radius_pos hR j⟩
  unfold radius
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul R

variable {X : Type*} {U A g e : ℕ → X → ℝ}

/-- A disjoint family need not be summable in the uniform norm.
The tail at each point is either zero or a single term. -/
theorem disjoint_series {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hs : ∀ x, ∃ k, ∀ i, i ≠ k → g i x = 0) (hb : ∀ i x, |g i x| ≤ a i) :
    TendstoUniformly (fun N x => ∑ i ∈ Finset.range N, g i x)
      (fun x => ∑' i, g i x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro d hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop N] with j hj x
  obtain ⟨k,hk⟩ := hs x
  rw [tsum_eq_single k hk]
  by_cases h : k ∈ Finset.range j
  · rw [Finset.sum_eq_single_of_mem k h (fun i _ hi => hk i hi),dist_self]
    exact hd
  · have hz : ∑ i ∈ Finset.range j, g i x = 0 :=
      Finset.sum_eq_zero fun i hi => hk i (by rintro rfl; exact h hi)
    rw [hz,Real.dist_eq,sub_zero]
    exact (hb k x).trans_lt (hN k (hj.trans (not_lt.mp (mt Finset.mem_range.mpr h))))

theorem uniform_of_summable_increments {a : ℕ → ℝ}
    (ha : Summable a) (h : ∀ j x, |U (j+1) x - U j x| ≤ a j) :
    ∃ u, TendstoUniformly U u atTop := by
  let d (j : ℕ) (x : X) := U (j+1) x - U j x
  have ht := tendstoUniformly_tsum_nat (f:=d) ha fun j x =>
    (Real.norm_eq_abs _).le.trans (h j x)
  have hc : TendstoUniformly (fun _ : ℕ => U 0) (U 0) atTop :=
    Metric.tendstoUniformly_iff.mpr fun _ hε => Eventually.of_forall fun _ _ =>
      (dist_self _).trans_lt hε
  have he : (fun N x => ∑ i ∈ Finset.range N, d i x) + (fun _ : ℕ => U 0) = U := by
    funext N x
    change (∑ i ∈ Finset.range N, (U (i+1) x - U i x)) + U 0 x = U N x
    rw [Finset.sum_range_sub (fun i => U i x), sub_add_cancel]
  exact ⟨_,he ▸ ht.add hc⟩

/-- The two pointwise bounds are the output of the rescaled matrix
estimates. The constant C may absorb the fixed coordinate comparison. -/
structure LogIncrements (A g e : ℕ → X → ℝ) (Ω : ℝ → ℝ) (R ε C : ℝ) : Prop where
  initial : ∀ x, A 0 x = 0
  increment : ∀ j x, A (j+1) x - A j x = g j x + e j x
  sparse : ∀ x, ∃ k, ∀ i, i ≠ k → g i x = 0
  annulus : ∀ j x, |g j x| ≤ C * (ε * Ω (radius R j))
  error : ∀ j x, |e j x| ≤ C * (ε * Ω (radius R j)) * weight Ω R ε j

theorem LogIncrements.formula (h : LogIncrements A g e Ω R ε C) (N : ℕ) (x : X) :
    A N x = (∑ i ∈ Finset.range N, g i x) + ∑ i ∈ Finset.range N, e i x := by
  have hs := Finset.sum_range_sub (fun i => A i x) N
  simp_rw [h.increment] at hs
  rw [Finset.sum_add_distrib,h.initial,sub_zero] at hs
  exact hs.symm

theorem LogIncrements.convergence (h : LogIncrements A g e Ω R ε C)
    (hR : 0 < R) (hC : 0 ≤ C) (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) :
    ∃ F, TendstoUniformly A F atTop := by
  have ht : Tendsto (fun j => C * (ε * Ω (radius R j))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (((hΩ.comp (radius_tends hR)).const_mul ε).const_mul C)
  have hg := disjoint_series ht h.sparse h.annulus
  have he := tendstoUniformly_tsum_nat (f:=e) ((weight_summable hR hd).mul_left C)
    fun j x => (Real.norm_eq_abs _).le.trans ((h.error j x).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (hd j).2)
        (weight_bounds hR hd j).1))
  have ha : A = (fun N x => ∑ i ∈ Finset.range N, g i x) +
      (fun N x => ∑ i ∈ Finset.range N, e i x) := funext fun N => funext (h.formula N)
  rw [ha]
  exact ⟨_,hg.add he⟩

private theorem sum_two {f : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hb : ∀ i, |f i| ≤ D)
    (a b : ℕ) (hz : ∀ i, i ≠ a → i ≠ b → f i = 0) (N : ℕ) :
    |∑ i ∈ Finset.range N, f i| ≤ 2 * D := by
  have h (i : ℕ) : |f i| ≤ (if i = a then D else 0) + (if i = b then D else 0) := by
    by_cases ha : i = a
    · rw [ite_eq_left ha]
      exact (hb i).trans (le_add_of_nonneg_right (by split <;> first | exact hD | exact le_rfl))
    by_cases hc : i = b
    · rw [ite_eq_right ha,ite_eq_left hc,zero_add]
      exact hb i
    simp [hz i ha hc,ha,hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> linarith

/-- The same finite constants work for every partial sum. The local
oscillation bound is given in terms of min(1,d/radius), independent of
how the chart distance is represented. -/
theorem LogIncrements.oscillation (h : LogIncrements A g e Ω R ε C)
    (hR : R ∈ Ioc 0 r₀) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (x y : X) {d : ℝ} (hdist : d ∈ Icc 0 r₀)
    (hg : ∀ i, |g i x - g i y| ≤ C * (ε * Ω (radius R i)) * min 1 (d / radius R i))
    (he' : ∀ i, |e i x - e i y| ≤ C * (ε * Ω (radius R i)) * min 1 (d / radius R i) *
      weight Ω R ε i) (N : ℕ) :
    |A N x - A N y| ≤ C * ε * Ω d * (2 + 16*R/9) := by
  let D := C * ε * Ω d
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC he)
    (hz ▸ hm (left_mem_Icc.mpr (hdist.1.trans hdist.2)) hdist hdist.1)
  have hb (i : ℕ) : C * (ε * Ω (radius R i)) * min 1 (d / radius R i) ≤ D := by
    have hi := Ioc_subset_Ioc_right hR.2 (radius_mem hR.1 i)
    have := mul_le_mul_of_nonneg_left (concave_scale_min hm hc hz hi hdist) (mul_nonneg hC he)
    simpa only [D,mul_assoc] using this
  obtain ⟨a,ha⟩ := h.sparse x
  obtain ⟨b,hb'⟩ := h.sparse y
  have h₁ := sum_two (f:=fun i => g i x - g i y) hD
    (fun i => (hg i).trans (hb i)) a b (fun i ia ib => by rw [ha i ia,hb' i ib,sub_self]) N
  have h₂ : |∑ i ∈ Finset.range N, (e i x - e i y)| ≤ D * (16 * R / 9) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight hR.1 hd N) hD)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (he' i).trans
      (mul_le_mul_of_nonneg_right (hb i) (weight_bounds hR.1 hd i).1)
  rw [h.formula,h.formula,add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change 2 * D + D * (16*R/9) ≤ D * (2 + 16*R/9)
  exact le_of_eq (by ring)

theorem LogIncrements.bound (h : LogIncrements A g e Ω R ε C)
    (hR : R ∈ Ioc 0 r₀) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hd : ∀ j, ε * Ω (radius R j) ∈ Icc 0 1)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hz : Ω 0 = 0)
    (x : X) (N : ℕ) : |A N x| ≤ C * ε * Ω R * (1 + 16*R/9) := by
  let D := C * ε * Ω R
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC he)
    (hz ▸ hm (left_mem_Icc.mpr (hR.1.le.trans hR.2)) (Ioc_subset_Icc_self hR) hR.1.le)
  have hb (i : ℕ) : C * (ε * Ω (radius R i)) ≤ D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm
      (Ioc_subset_Icc_self (Ioc_subset_Ioc_right hR.2 (radius_mem hR.1 i)))
      (Ioc_subset_Icc_self hR) (radius_mem hR.1 i).2) (mul_nonneg hC he)
  obtain ⟨a,ha⟩ := h.sparse x
  have h₁ : |∑ i ∈ Finset.range N, g i x| ≤ D := by
    by_cases hx : a ∈ Finset.range N
    · rw [Finset.sum_eq_single_of_mem a hx (fun i _ hi => ha i hi)]
      exact (h.annulus a x).trans (hb a)
    rw [Finset.sum_eq_zero (fun i hi => ha i (by rintro rfl; exact hx hi)),abs_zero]
    exact hD
  have h₂ : |∑ i ∈ Finset.range N, e i x| ≤ D * (16 * R / 9) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight hR.1 hd N) hD)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h.error i x).trans
      (mul_le_mul_of_nonneg_right (hb i) (weight_bounds hR.1 hd i).1)
  rw [h.formula]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change D + D * (16*R/9) ≤ D * (1 + 16*R/9)
  exact le_of_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {n : ℕ} {o : M} {w : E} {b K H : ℝ}

/-- The limiting datum in the necessity argument, conditional on the
geometric realization of the cutoffs and the local matrix estimates.
Neither convergence, global membership of the data in the class, nor
the divergence of a second difference is an input. -/
theorem limiting_obstruction {U A g e : ℕ → M → ℝ} (hd : Module.finrank ℝ E = 2*n)
    (hn : 2 ≤ n) (hJ : IsComplexField J) (hw' : ‖w‖ = 1)
    (hR : R ∈ Ioc 0 r₀) (hr : r₀ ≤ 1) (he : 0 < ε) (hg : 0 < γ) (hC : 0 ≤ C)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω)
    (hz : Ω 0 = 0) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hdiv : ¬ DiniAt Ω r₀ 1)
    (hδ : ε * Ω R ≤ 1) (hK : C * ε * Ω R * (1 + 16*R/9) ≤ K)
    (hsmall : C * ε * (2 + 16*R/9) ≤ 1)
    (hseq : ∀ j, solution n hw hχ (U j) (A j) b)
    (hu : ∀ j x, |U (j+1) x - U j x| ≤ H * radius R j)
    (hs : Localized U A o)
    (ha : AxisCorrections U o (axis o w) R γ (stretch n Ω R ε))
    (hlog : LogIncrements A g e Ω R ε C)
    (hann : ∀ x y, dist x y ≤ r₀ → ∀ i,
      |g i x - g i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i))
    (herr : ∀ x y, dist x y ≤ r₀ → ∀ i,
      |e i x - e i y| ≤ C * (ε * Ω (radius R i)) * min 1 (dist x y / radius R i) *
        weight Ω R ε i) :
    (∀ j, (∀ x, |A j x| ≤ K) ∧ IsDataModulus (A j) Ω r₀) ∧
    ∃ F, TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧
      IsDataModulus F Ω r₀ ∧ ¬ ∃ v c, solution n hw hχ v F c := by
  have hr₀ := hR.1.trans_le hR.2
  have hnn : ∀ t ∈ Icc 0 r₀, 0 ≤ Ω t := fun _ ht =>
    hz ▸ hm (left_mem_Icc.mpr hr₀.le) ht ht.1
  have hδ' (i : ℕ) : ε * Ω (radius R i) ∈ Icc 0 1 := by
    have hi := Ioc_subset_Icc_self (Ioc_subset_Ioc_right hR.2 (radius_mem hR.1 i))
    exact ⟨mul_nonneg he.le (hnn _ hi),(mul_le_mul_of_nonneg_left
      (hm hi (Ioc_subset_Icc_self hR) (radius_mem hR.1 i).2) he.le).trans hδ⟩
  have hbound (j : ℕ) (x : M) := (hlog.bound hR hC he.le hδ' hm hz x j).trans hK
  have hosc (j : ℕ) (x y : M) (h : dist x y ≤ r₀) :
      |A j x - A j y| ≤ Ω (dist x y) := by
    have hxy : dist x y ∈ Icc 0 r₀ := ⟨dist_nonneg,h⟩
    apply (hlog.oscillation hR hC he.le hδ' hm hc hz x y hxy
      (hann x y h) (herr x y h) j).trans
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (hnn _ hxy) hsmall
  refine ⟨fun j => ⟨hbound j,hr₀,hr,hnn,hm,hz,hΩ,hosc j⟩,?_⟩
  obtain ⟨F,hf⟩ := hlog.convergence hR.1 hC hδ' hΩ
  have hsum : Summable (radius R) := (summable_geometric_of_lt_one (by norm_num :
    (0:ℝ) ≤ 1/4) (by norm_num)).mul_left R
  obtain ⟨u,hu'⟩ := uniform_of_summable_increments (hsum.mul_left H) hu
  refine ⟨F,hf,fun x => le_of_tendsto (hf.tendsto_at x).abs
    (Eventually.of_forall fun j => hbound j x),⟨hr₀,hr,hnn,hm,hz,hΩ,?_⟩,?_⟩
  · exact fun x y h => le_of_tendsto ((hf.tendsto_at x).sub (hf.tendsto_at y)).abs
      (Eventually.of_forall fun j => hosc j x y h)
  · exact no_classical_of_cutoffs hd hn hJ hw' hR.1 hR.2 he hg (hm.mono Ioc_subset_Icc_self)
      (fun t ht => hnn t (Ioc_subset_Icc_self ht)) hdiv hseq hu' hf hs ha

end MAKH.ABSharp
