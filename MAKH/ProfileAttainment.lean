module

public import MAKH.ProfileCost
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Strong compactness of a maximizing subsequence in MA §3.1

An alternative to the weak compactness argument at the positive scale.
A midpoint estimate shows that the sequence is Cauchy as soon as the
finite-dimensional projection converges. In the application H is L²,
π h is σ times the projection coefficient and A(P) is m W Ψ(P).
-/

noncomputable section

open Filter Topology Set

namespace MAKH.Profile

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {π : H →L[ℝ] E} {B κ C D P : ℝ} {S : Set H} {A : ℝ → ℝ} {F : H → ℝ}

/-- The Hilbert quadratic form obtained from the projection identity. -/
def energy (π : H →L[ℝ] E) (B : ℝ) (u : H) : ℝ :=
  (1 + B) * ‖u‖ ^ 2 - B * ‖π u‖ ^ 2

private theorem energy_bounds (hπ : ∀ u, ‖π u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    {u : H} (hu : ‖u‖ ≤ D) :
    0 ≤ energy π B u ∧ energy π B u ≤ (1+B) * D ^ 2 := by
  unfold energy
  constructor
  · have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hπ u)
    linarith only [mul_le_mul_of_nonneg_left h hB, sq_nonneg ‖u‖]
  · exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hu)).mpr hu)
        (by positivity))

theorem energy_midpoint (π : H →L[ℝ] E) (B : ℝ) (u v : H) :
    4 * ((energy π B u + energy π B v) / 2 - energy π B (midpoint ℝ u v)) =
      (1 + B) * ‖u - v‖ ^ 2 - B * ‖π u - π v‖ ^ 2 := by
  unfold energy
  rw [midpoint_eq_smul_add, map_smul, map_add, norm_smul, norm_smul]
  norm_num
  linear_combination -(1+B) * parallelogram_law_with_norm ℝ u v +
    B * parallelogram_law_with_norm ℝ (π u) (π v)

/-- Midpoint defect, with all factors retained. A semiconcavity estimate on
the numerator compensates for its possible lack of weak continuity. -/
theorem midpoint_defect (hπ : ∀ u, ‖π u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    (hs : Convex ℝ S) (hb : ∀ u ∈ S, ‖u‖ ≤ D)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * D ^ 2 → κ * (t-s) ≤ A t - A s)
    (hf : ∀ u ∈ S, ∀ v ∈ S, (F u + F v) / 2 ≤ F (midpoint ℝ u v) + C * ‖u - v‖ ^ 2 / 8)
    (hmax : ∀ u ∈ S, F u ≤ A (energy π B u)) {u v : H} (hu : u ∈ S) (hv : v ∈ S) :
    (2 * κ * (1+B) - C) * ‖u - v‖ ^ 2 ≤
      8 * (A ((energy π B u + energy π B v) / 2) - (F u + F v) / 2) +
        2 * κ * B * ‖π u - π v‖ ^ 2 := by
  have hm := hs.midpoint_mem hu hv
  have hmid := energy_midpoint π B u v
  have hd : energy π B (midpoint ℝ u v) ≤ (energy π B u + energy π B v) / 2 := by
    have h := (energy_bounds hπ hB (le_refl ‖u-v‖)).1
    rw [energy, map_sub] at h
    linarith only [h, hmid]
  have ht : (energy π B u + energy π B v) / 2 ≤ (1+B) * D ^ 2 := by
    linarith only [(energy_bounds hπ hB (hb _ hu)).2, (energy_bounds hπ hB (hb _ hv)).2]
  have hA := ha _ _ (energy_bounds hπ hB (hb _ hm)).1 hd ht
  linarith only [hA, hmax _ hm, hf u hu v hv, congrArg (κ * ·) hmid]

private theorem strong_cauchy {u : ℕ → H} {a : E}
    (hπ : ∀ u, ‖π u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    (hs : Convex ℝ S) (hb : ∀ u ∈ S, ‖u‖ ≤ D)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * D ^ 2 → κ * (t-s) ≤ A t - A s)
    (hf : ∀ u ∈ S, ∀ v ∈ S, (F u + F v) / 2 ≤ F (midpoint ℝ u v) + C * ‖u - v‖ ^ 2 / 8)
    (hmax : ∀ u ∈ S, F u ≤ A (energy π B u))
    (hgap : C < 2 * κ * (1+B)) (hA : ContinuousAt A P)
    (hu : ∀ n, u n ∈ S) (hp : Tendsto (fun n => energy π B (u n)) atTop (𝓝 P))
    (hn : Tendsto (fun n => F (u n)) atTop (𝓝 (A P)))
    (hm : Tendsto (fun n => π (u n)) atTop (𝓝 a)) :
    CauchySeq u := by
  let T := 2 * κ * (1+B) - C
  have ht : 0 < T := sub_pos.mpr hgap
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hpm : Tendsto (fun ij : ℕ × ℕ =>
      (energy π B (u ij.1) + energy π B (u ij.2)) / 2) atTop (𝓝 P) := by
    simpa only [Function.comp_def, add_self_div_two] using
      ((hp.comp h₁).add (hp.comp h₂)).div_const (2 : ℝ)
  have hnm : Tendsto (fun ij : ℕ × ℕ =>
      (F (u ij.1) + F (u ij.2)) / 2) atTop (𝓝 (A P)) := by
    simpa only [Function.comp_def, add_self_div_two] using
      ((hn.comp h₁).add (hn.comp h₂)).div_const (2 : ℝ)
  have hv := (((hm.comp h₁).sub (hm.comp h₂)).norm.pow 2).const_mul (2 * κ * B)
  have hw := ((((hA.tendsto.comp hpm).sub hnm).const_mul 8).add hv).div_const T
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_div] at hw
  have hsquare : Tendsto (fun ij : ℕ × ℕ => ‖u ij.1 - u ij.2‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun _ => sq_nonneg _) ?_
    intro ij
    apply (le_div_iff₀ ht).mpr
    rw [mul_comm]
    exact midpoint_defect hπ hB hs hb ha hf hmax (hu _) (hu _)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using hsquare.sqrt

/-- After choosing centers and costs converging to a positive scale,
a maximizing sequence has a strongly convergent subsequence. Only
the projection is required to be finite-dimensional. -/
theorem attain_positive_scale [CompleteSpace H] [FiniteDimensional ℝ E]
    (hπ : ∀ u, ‖π u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    (hs : Convex ℝ S) (hcl : IsClosed S) (hb : ∀ u ∈ S, ‖u‖ ≤ D)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * D ^ 2 → κ * (t-s) ≤ A t - A s)
    (hf : ∀ u ∈ S, ∀ v ∈ S, (F u + F v) / 2 ≤ F (midpoint ℝ u v) + C * ‖u - v‖ ^ 2 / 8)
    (hmax : ∀ u ∈ S, F u ≤ A (energy π B u))
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P) (hA : ContinuousAt A P)
    (hF : ContinuousOn F S)
    (u : ℕ → H) (hu : ∀ n, u n ∈ S) (hp : Tendsto (fun n => energy π B (u n)) atTop (𝓝 P))
    (hn : Tendsto (fun n => F (u n)) atTop (𝓝 (A P))) :
    ∃ x ∈ S, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 x) ∧
      energy π B x = P ∧ 0 < energy π B x ∧ F x = A (energy π B x) := by
  have hball (n : ℕ) : π (u n) ∈ Metric.closedBall (0 : E) D := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hπ _).trans (hb _ (hu n))
  obtain ⟨a, _, j, hj, hv⟩ := (isCompact_closedBall (0 : E) D).tendsto_subseq hball
  have hj' := hj.tendsto_atTop
  have hc := strong_cauchy (u := u ∘ j) hπ hB hs hb ha hf hmax hgap hA
    (fun n => hu (j n)) (hp.comp hj') (hn.comp hj') hv
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : ∀ᶠ n in atTop, (u ∘ j) n ∈ S := Eventually.of_forall fun n => hu (j n)
  have hxs := hcl.mem_of_tendsto hx hmem
  have he : Continuous (energy π B) := by unfold energy; fun_prop
  have hpx : energy π B x = P :=
    tendsto_nhds_unique (he.continuousAt.tendsto.comp hx) (hp.comp hj')
  have hfx : F x = A P :=
    tendsto_nhds_unique ((hF x hxs).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx, hmem⟩)) (hn.comp hj')
  exact ⟨x, hxs, j, hj, hx, hpx, hpx.symm ▸ hP, hfx.trans (congrArg A hpx.symm)⟩

end MAKH.Profile
