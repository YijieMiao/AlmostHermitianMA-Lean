module

public import MAKH.MollifyChart
public import MAKH.MollifyModulus

@[expose] public section

/-! Global smooth approximation with uniform modulus on a compact smooth manifold,
MA §4.2, using a finite smooth partition of unity subordinate to coordinate neighborhoods.
The constant is chosen before the input, the modulus or the accuracy. -/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.Mollify

private theorem weighted_eval {ι : Type*} [Fintype ι] {p u : ι → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {b d : ℝ} (hu : ∀ i, p i ≠ 0 → |u i - b| ≤ d) :
    |(∑ i, p i * u i) - b| ≤ d := by
  calc
    _ = |∑ i, p i * (u i - b)| := by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, |p i * (u i - b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * d := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hu i hi) (hn i)
    _ = d := by rw [← Finset.sum_mul,hs,one_mul]

private theorem weighted_term {a b u v A d L : ℝ} (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hl : |a-b| ≤ L)
    (hu : a ≠ 0 → |u| ≤ A) (hv : b ≠ 0 → |v| ≤ A)
    (huv : a ≠ 0 → b ≠ 0 → |u-v| ≤ d) :
    |a*u - b*v| ≤ a*d + A*L := by
  have hl' := (abs_nonneg _).trans hl
  by_cases hb : b = 0
  · subst b
    rw [sub_zero] at hl
    rw [zero_mul,sub_zero,abs_mul,mul_comm]
    by_cases h : a = 0
    · simp only [h, abs_zero, mul_zero, zero_mul, zero_add] at *
      exact mul_nonneg hA hl'
    exact (mul_le_mul (hu h) hl (abs_nonneg _) ((abs_nonneg _).trans (hu h))).trans
      (le_add_of_nonneg_left (mul_nonneg ha hd))
  have hbound : |(a-b)*v| ≤ A*L := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hv hb) hl (abs_nonneg _) ((abs_nonneg _).trans (hv hb))
  by_cases h : a = 0
  · simpa [h] using hbound
  rw [show a*u - b*v = a*(u-v) + (a-b)*v by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hbound)
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (huv h hb) ha

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

/-- A fixed set of charts and a fixed partition work simultaneously for all
inputs bounded by A. The maximal data radius shrinks from R to R/C. -/
theorem smooth_approximation (hd : ChartDistance E M) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R : ℝ), IsDataModulus F Ω R →
      (∀ x, |F x| ≤ A) → ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧ IsDataModulus (G n) (scaled C Ω) (R/C) := by
  classical
  choose W D ho hx hD hw using local_smoothing hd
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hcov : univ ⊆ ⋃ i : ↥t, W i := by
    intro x h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht h)
    obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hix⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ
    (fun i : ↥t => W i) (fun i => ho _) hcov
  choose L hL hLip using fun i : ↥t => smooth_lipschitz hd (p i).contMDiff
  let C := 1 + (∑ i : ↥t, D i) + (∑ i : ↥t, A * L i)
  have hsumD : 0 ≤ ∑ i : ↥t, D i := Finset.sum_nonneg fun i _ => zero_le_one.trans (hD i)
  have hsumL : 0 ≤ ∑ i : ↥t, A * L i :=
    Finset.sum_nonneg fun i _ => mul_nonneg ha (hL i)
  have hC : 1 ≤ C := by unfold C; linarith
  have hDC (i : ↥t) : D i ≤ C := by
    have hh : D i ≤ ∑ j : ↥t, D j :=
      Finset.single_le_sum (fun (j : ↥t) _ => zero_le_one.trans (hD j)) (Finset.mem_univ i)
    unfold C
    linarith
  have hLC : (∑ i : ↥t, A * L i) ≤ C := by unfold C; linarith
  have hs (x : M) : (∑ i : ↥t, p i x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (mem_univ x)
  have hw' (i : ↥t) (x : M) (h : p i x ≠ 0) : x ∈ W i :=
    hp i (subset_tsupport _ h)
  refine ⟨C,hC,?_⟩
  intro F Ω R hm hb
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  choose g hsm hev hpair using fun (n : ℕ) (i : ↥t) =>
    hw i F Ω R A (e n) hm hb (by unfold e; positivity)
  let G (n : ℕ) (x : M) := ∑ i : ↥t, p i x * g n i x
  have herr (n : ℕ) (x : M) : |G n x - F x| ≤ e n :=
    weighted_eval (fun i => p.nonneg i x) (hs x)
      (fun i hi => (hev n i x (hw' i x hi)).2)
  refine ⟨G, ?_, fun n => ⟨?_, ?_, herr n, scaled_modulus hC hm ?_⟩⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    intro x
    rw [dist_comm, Real.dist_eq]
    exact (herr n x).trans_lt hn
  · have hc := hp.contMDiff_finsum_smul (fun i => ho i) (hsm n)
    simpa only [G, finsum_eq_sum_of_fintype, smul_eq_mul] using hc
  · intro x
    have hh : |G n x - 0| ≤ A := weighted_eval (fun i => p.nonneg i x) (hs x)
      (fun i hi => by rw [sub_zero]; exact (hev n i x (hw' i x hi)).1)
    rwa [sub_zero] at hh
  intro x y hxy
  have hCR : C * dist x y ≤ R := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hC)).mp hxy
  have hdist : C * dist x y ∈ Icc 0 R :=
    ⟨mul_nonneg (zero_le_one.trans hC) dist_nonneg, hCR⟩
  have hO := hm.2.2.1 _ hdist
  unfold G
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : ↥t, (p i x * Ω (C*dist x y) + A * (L i * dist x y)) := by
      apply Finset.sum_le_sum
      intro i _
      refine weighted_term (p.nonneg i x) ha hO (hLip i x y)
        (fun h => (hev n i x (hw' i x h)).1) (fun h => (hev n i y (hw' i y h)).1) ?_
      intro h₁ h₂
      have hl := mul_le_mul_of_nonneg_right (hDC i) (dist_nonneg (x := x) (y := y))
      exact (hpair n i x (hw' i x h₁) y (hw' i y h₂) (hl.trans hCR)).trans
        (hm.2.2.2.1 ⟨mul_nonneg (zero_le_one.trans (hD i)) dist_nonneg,hl.trans hCR⟩ hdist hl)
    _ ≤ scaled C Ω (dist x y) := by
      simp_rw [← mul_assoc A, Finset.sum_add_distrib, ← Finset.sum_mul, hs,one_mul,scaled,mul_add]
      exact add_le_add (le_mul_of_one_le_left hO hC) (mul_le_mul_of_nonneg_right hLC dist_nonneg)

end MAKH.Mollify
