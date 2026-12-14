module

public import MAKH.ProfileAttainment

@[expose] public section

/-!
# Attainment in the constrained L² space

The projection and both constraints are established on actual L²
equivalence classes. All formulas with chosen representatives are
justified by almost everywhere equalities.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {z : α → ℝ} {σ ρ B C P κ : ℝ}

omit [CompleteSpace E] in
private theorem z_integrable (hz : MemLp z 2 μ) (u : Lp E 2 μ) :
    Integrable (fun x => z x • u x) μ := by
  apply (hz.norm.integrable_mul (Lp.memLp u).norm).mono'
    (hz.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_smul (z x) (u x)).le

omit [CompleteSpace E] in
private theorem sqnorm (u : Lp E 2 μ) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The contraction T used in the finite-dimensional compactness argument
is precisely σ times the optimal coefficient. -/
theorem l2_projection (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    ∃ T : Lp E 2 μ →L[ℝ] E, (∀ u, T u = σ • coeff μ z u) ∧
      (∀ u, ‖T u‖ ≤ ‖u‖) ∧ ∀ B u, energy T B u = cost μ z B u := by
  let T : Lp E 2 μ →ₗ[ℝ] E :=
    { toFun := fun u => σ • coeff μ z u
      map_add' := by
        intro u v
        have he : (∫ x, z x • (u + v) x ∂μ) =
            (∫ x, z x • u x ∂μ) + ∫ x, z x • v x ∂μ := by
          rw [← integral_add (z_integrable hz u) (z_integrable hz v)]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_add u v] with x hx
          rw [hx, Pi.add_apply, smul_add]
        simp only [coeff, he, smul_add]
      map_smul' := by
        intro s u
        have he : (∫ x, z x • (s • u) x ∂μ) = s • ∫ x, z x • u x ∂μ := by
          rw [← integral_smul]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul s u] with x hx
          rw [hx, Pi.smul_apply, smul_comm]
        simp only [coeff, he, RingHom.id_apply]
        rw [smul_comm _ s, smul_comm σ s] }
  have ht (u : Lp E 2 μ) : ‖T u‖ ≤ ‖u‖ := by
    have hh := (cost_bounds hz (Lp.memLp u) hσ hs (B := 0) le_rfl).2.2
    rw [cost, zero_mul, add_zero, sqnorm, Real.sqrt_sq (norm_nonneg _)] at hh
    change ‖σ • coeff μ z u‖ ≤ _
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
  refine ⟨T.mkContinuous 1 (fun u => by simpa using ht u), fun _ => rfl, ht, ?_⟩
  intro B u
  change (1 + B) * ‖u‖ ^ 2 - B * ‖σ • coeff μ z u‖ ^ 2 = _
  rw [(cost_identity hz (Lp.memLp u) hσ hs B).1, sqnorm, norm_smul, Real.norm_eq_abs,
    abs_of_pos hσ, mul_pow, mul_assoc B]

/-- The mean-zero and essential pointwise ball constraints. -/
def feasible (μ : Measure α) (ρ : ℝ) : Set (Lp E 2 μ) :=
  {u | (∫ x, u x ∂μ) = 0 ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ ρ}

variable [IsProbabilityMeasure μ]

private theorem mean_map (μ : Measure α) [IsProbabilityMeasure μ] :
    ∃ T : Lp E 2 μ →L[ℝ] E, ∀ u, T u = ∫ x, u x ∂μ := by
  obtain ⟨T, ht, _⟩ := l2_projection (E := E) (z := fun _ => 1) (μ := μ)
    (memLp_const _) one_pos (by simp)
  exact ⟨T, fun u => by simp [ht, coeff]⟩

theorem feasible_closed : IsClosed (feasible (E := E) μ ρ) := by
  obtain ⟨T, ht⟩ := mean_map (E := E) μ
  apply IsSeqClosed.isClosed
  intro u x hu hx
  constructor
  · rw [← ht]
    have hh := T.continuous.continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique hh
      (tendsto_const_nhds.congr (fun n => ((ht (u n)).trans (hu n).1).symm))
  · obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    have he : ∀ᵐ t ∂μ, ∀ n, ‖u n t‖ ≤ ρ := ae_all_iff.mpr fun n => (hu n).2
    filter_upwards [hj, he] with t h h'
    exact le_of_tendsto' h.norm fun n => h' (j n)

theorem feasible_convex : Convex ℝ (feasible (E := E) μ ρ) := by
  obtain ⟨T, ht⟩ := mean_map (E := E) μ
  intro u hu v hv a b ha hb hab
  constructor
  · rw [← ht, map_add, map_smul, map_smul, ht, ht, hu.1, hv.1, smul_zero, smul_zero, add_zero]
  · filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,
      Lp.coeFn_smul b v, hu.2, hv.2] with t h h₁ h₂ h₃ h₄
    rw [h, Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₃ ha)
      (mul_le_mul_of_nonneg_left h₄ hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Strong attainment for the actual L² profiles at a positive limiting
cost. The hypotheses on U are pointwise on the tangent ball. In the
paper the additive constant φ(x) is absorbed into U. -/
theorem attain_l2 [FiniteDimensional ℝ E] {U : E → ℝ} {A : ℝ → ℝ} {M : ℝ}
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hU : Continuous U)
    (hl : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖U u - U v‖ ≤ M * ‖u-v‖)
    (hf : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      (U u + U v) / 2 ≤ U (midpoint ℝ u v) + C * ‖u-v‖ ^ 2 / 8)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → κ * (t-s) ≤ A t - A s)
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P) (hA : ContinuousAt A P)
    (hmax : ∀ u ∈ feasible (E := E) μ ρ, (∫ x, U (u x) ∂μ) ≤ A (cost μ z B u))
    (u : ℕ → Lp E 2 μ) (hu : ∀ n, u n ∈ feasible μ ρ)
    (hp : Tendsto (fun n => cost μ z B (u n)) atTop (𝓝 P))
    (hn : Tendsto (fun n => ∫ x, U (u n x) ∂μ) atTop (𝓝 (A P))) :
    ∃ v ∈ feasible (E := E) μ ρ, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (u ∘ j) atTop (𝓝 v) ∧ cost μ z B v = P ∧ 0 < cost μ z B v ∧
      (∫ x, U (v x) ∂μ) = A (cost μ z B v) := by
  let F := fun w : Lp E 2 μ => ∫ x, U (w x) ∂μ
  obtain ⟨T, _, ht, he⟩ := l2_projection (E := E) hz hσ hs
  have hb (v : Lp E 2 μ) (hv : v ∈ feasible μ ρ) : ‖v‖ ≤ ρ := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hρ hv.2
  have hi (v : Lp E 2 μ) (hv : v ∈ feasible μ ρ) : Integrable (fun x => U (v x)) μ := by
    apply (integrable_const (M * ρ + ‖U 0‖)).mono'
      (hU.comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable)
    filter_upwards [hv.2] with t hx
    have hv' := hl (v t) 0 hx (by simpa using hρ)
    rw [sub_zero] at hv'
    exact (norm_le_norm_sub_add _ (U 0)).trans
      (add_le_add (hv'.trans (mul_le_mul_of_nonneg_left hx hM)) le_rfl)
  have hfl : LipschitzOnWith ⟨M,hM⟩ F (feasible μ ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(∫ t, U (v t) ∂μ) - ∫ t, U (w t) ∂μ‖ ≤ M * ‖v-w‖
    rw [← integral_sub (hi v hv) (hi w hw)]
    have hc : ‖∫ t, U (v t) - U (w t) ∂μ‖ ≤ ∫ t, M * ‖(v-w) t‖ ∂μ := by
      apply norm_integral_le_of_norm_le (((Lp.memLp (v-w)).integrable (by norm_num)).norm.const_mul M)
      filter_upwards [hv.2, hw.2, Lp.coeFn_sub v w] with t hvt hwt ht'
      rw [ht', Pi.sub_apply]
      exact hl _ _ hvt hwt
    rw [integral_const_mul] at hc
    have hq := first_moment_le_rms (Lp.memLp (v-w))
    rw [sqnorm, Real.sqrt_sq (norm_nonneg _)] at hq
    exact hc.trans (mul_le_mul_of_nonneg_left hq hM)
  have hmid (v : Lp E 2 μ) (hv : v ∈ feasible μ ρ) (w) (hw : w ∈ feasible μ ρ) :
      (F v + F w) / 2 ≤ F (midpoint ℝ v w) + C * ‖v - w‖ ^ 2 / 8 := by
    have hm := feasible_convex.midpoint_mem hv hw
    have h₁ : Integrable (fun t => (U (v t) + U (w t)) / 2) μ :=
      ((hi v hv).add (hi w hw)).div_const _
    have h₂ : Integrable (fun t => C * ‖(v-w) t‖ ^ 2 / 8) μ :=
      ((Lp.memLp (v-w)).norm.integrable_sq.const_mul _).div_const _
    have h₃ : Integrable (fun t => U ((midpoint ℝ v w) t) + C * ‖(v-w) t‖ ^ 2 / 8) μ :=
      (hi _ hm).add h₂
    have hle : (∫ t, (U (v t) + U (w t)) / 2 ∂μ) ≤
        ∫ t, U ((midpoint ℝ v w) t) + C * ‖(v-w) t‖ ^ 2 / 8 ∂μ := by
      apply integral_mono_ae h₁ h₃
      filter_upwards [hv.2, hw.2, Lp.coeFn_sub v w, Lp.coeFn_add v w,
        Lp.coeFn_smul (⅟(2:ℝ)) (v+w)] with t hvt hwt hs' ha' hc'
      rw [midpoint_eq_smul_add, hc', Pi.smul_apply, ha', Pi.add_apply, hs', Pi.sub_apply]
      simpa only [midpoint_eq_smul_add] using hf _ _ hvt hwt
    rw [integral_div, integral_add (hi v hv) (hi w hw), integral_add (hi _ hm) h₂,
      integral_div, integral_const_mul, sqnorm] at hle
    exact hle
  have hmax' (v : Lp E 2 μ) (hv : v ∈ feasible μ ρ) : F v ≤ A (energy T B v) := by
    rw [he]
    exact hmax v hv
  have hp' : Tendsto (fun n => energy T B (u n)) atTop (𝓝 P) := by simpa only [he] using hp
  obtain ⟨v, hv, j, hj, ht', hpv, hpos, hfv⟩ :=
    attain_positive_scale ht hB feasible_convex feasible_closed hb ha hmid hmax' hgap
      hP hA hfl.continuousOn u hu hp' hn
  rw [he] at hpv hpos hfv
  exact ⟨v, hv, j, hj, ht', hpv, hpos, hfv⟩

end MAKH.Profile
